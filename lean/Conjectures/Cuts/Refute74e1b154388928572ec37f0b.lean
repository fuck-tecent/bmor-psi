import Mathlib
import Main
import Conjectures.Goldbach.LiLiuHypothesisSRefutation

open scoped BigOperators

namespace LiLiuCore

def N0 : ℕ := 22684

noncomputable def alpha (N : ℕ) : ℝ := 1 / Real.log N
noncomputable def beta : ℝ := 1 / 8

noncomputable def twin (p : ℕ) : ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1

noncomputable def sigma (N : ℕ) : ℝ :=
  2 * (∏' p : ℕ, twin p) *
    ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))

noncomputable def rho (u : ℝ) : ℝ :=
  if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0

noncomputable def mass : ℝ := ∫ u : ℝ, rho u ^ 2
noncomputable def energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2

noncomputable def U (l : ℕ) : ℝ :=
  Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)

noncomputable def theta (p : ℕ) : ℝ := if p.Prime then Real.log p else 0
noncomputable def kFun (N : ℕ) : ℕ := max 1 ⌊(Real.log N) ^ 2⌋₊

def rootCount (p : ℕ) : ℕ :=
  ((Finset.range p).filter (fun a => Nat.mod (a ^ 3 + 1) p = Nat.mod (4 * a) p)).card

noncomputable def fBump (u : ℝ) : ℝ := rho (4 * u - 3 / 2) / Real.sqrt (mass / 4)

noncomputable def splitMass (N : ℕ) : ℝ :=
  (∑ p ∈ (Finset.Ico 1 N).filter (fun p =>
    Nat.Coprime p N ∧ p ≠ 229 ∧ rootCount p = 3),
    fBump ((p : ℝ) / N) ^ 2 * theta p * theta (N - p)) / N

def rankAtLeast (mu : ℕ → ℝ) (l : ℕ) (t : ℝ) : Prop :=
  ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)

/-- Continuous weight in `normFunctional N0 f (alpha N0)` on `(0, 1]`. -/
noncomputable def normWeight (u : ℝ) : ℝ :=
  Real.rpow ((N0 : ℝ) * u) (2 * alpha N0) /
    (2 * Real.pi * (1 + Real.rpow ((N0 : ℝ) * u) (-2 * (beta - alpha N0))))

/-- 11 provable rational breakpoints `(b, cap)` with `normWeight u ≤ cap` on `(0, b]`. -/
def stepBps : List (ℚ × ℚ) :=
  [ (1 / 500, 187 / 1000),
    (1 / 200, 23 / 100),
    (1 / 100, 67 / 250),
    (1 / 50,  39 / 125),
    (1 / 25,  363 / 1000),
    (1 / 12,  427 / 1000),
    (1 / 6,   497 / 1000),
    (1 / 3,   289 / 500),
    (1 / 2,   79 / 125),
    (3 / 4,   691 / 1000),
    (1,       147 / 200) ]

def stepCapQ (u : ℚ) : ℚ :=
  match stepBps.find? (fun p => decide (u ≤ p.1)) with
  | some p => p.2
  | none => 147 / 200

/-- Piecewise-linear hat function on `[a, b, c]` with `a < b < c`, value `1` at `b`, `0` outside `(a, c)`. -/
noncomputable def hatFn (a b c u : ℝ) : ℝ :=
  if a < u ∧ u ≤ b then (u - a) / (b - a)
  else if b < u ∧ u < c then (c - u) / (c - b)
  else 0

/-- Piecewise-constant derivative of `hatFn a b c` (a.e. equal to `deriv`). -/
noncomputable def hatDeriv (a b c u : ℝ) : ℝ :=
  if a < u ∧ u < b then 1 / (b - a)
  else if b < u ∧ u < c then -1 / (c - b)
  else 0

/-- Exact B=1 operator bilinear form (unnormalized by `sigma N0`) for any `f g : ℝ → ℝ`. -/
noncomputable def opForm (f g : ℝ → ℝ) : ℝ :=
  sigma N0 * (∫ u in Set.Ioo (0 : ℝ) 1, f u * g (1 - u)) -
    (∑ n ∈ (Finset.Ioo 0 N0).filter (fun n => Nat.Coprime n N0),
      ArithmeticFunction.vonMangoldt n * ArithmeticFunction.vonMangoldt (N0 - n) *
        f ((n : ℝ) / N0) * g (((N0 - n : ℕ) : ℝ) / N0)) / (N0 : ℝ)

/-- Exact B=1 Hardy norm bilinear form using a.e. derivatives `df, dg`. -/
noncomputable def normForm (f df g dg : ℝ → ℝ) : ℝ :=
  ∫ u in Set.Ioo (0 : ℝ) 1,
    normWeight u * (f u / 2 - u * df u) * (g u / 2 - u * dg u)

/-- A compactly supported piecewise-linear function on `[2/N0, (N0-2)/N0]`, represented
    as a finite linear combination of hats on an ordered rational knot mesh `xs`. -/
structure HatSystem (D : ℕ) where
  knot : Fin (D + 2) → ℚ
  knot_strict : StrictMono knot
  knot_lo : knot 0 = 2 / (N0 : ℚ)
  knot_hi : knot ⟨D + 1, by omega⟩ = (N0 - 2 : ℚ) / (N0 : ℚ)

noncomputable def HatSystem.hat {D : ℕ} (S : HatSystem D) (i : Fin D) (u : ℝ) : ℝ :=
  hatFn (S.knot ⟨i.val, by omega⟩ : ℝ)
        (S.knot ⟨i.val + 1, by omega⟩ : ℝ)
        (S.knot ⟨i.val + 2, by omega⟩ : ℝ) u

noncomputable def HatSystem.hatD {D : ℕ} (S : HatSystem D) (i : Fin D) (u : ℝ) : ℝ :=
  hatDeriv (S.knot ⟨i.val, by omega⟩ : ℝ)
           (S.knot ⟨i.val + 1, by omega⟩ : ℝ)
           (S.knot ⟨i.val + 2, by omega⟩ : ℝ) u

noncomputable def HatSystem.linComb {D : ℕ} (S : HatSystem D) (w : Fin D → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin D, w i * S.hat i u

noncomputable def HatSystem.linCombD {D : ℕ} (S : HatSystem D) (w : Fin D → ℝ) (u : ℝ) : ℝ :=
  ∑ i : Fin D, w i * S.hatD i u

end LiLiuCore

namespace LiLiuTrack1
open LiLiuCore MeasureTheory Finset Real intervalIntegral
open scoped Topology
theorem witness_basic :
    Even LiLiuCore.N0 ∧ Real.exp 10 < (LiLiuCore.N0 : ℝ) ∧
    LiLiuCore.kFun LiLiuCore.N0 = 100 ∧
    10 < Real.log (LiLiuCore.N0 : ℝ) ∧ Real.log (LiLiuCore.N0 : ℝ) < 251 / 25 := by
 have e:exp 10<(N0:ℝ):=by
  rw [N0,show exp 10=exp 1^10 by simp [← exp_nat_mul]]
  exact (pow_lt_pow_left₀ (by linarith [exp_one_lt_d9]:exp 1<68/25) (exp_pos 1).le (by decide)).trans (by norm_num)
 have a:=(lt_log_iff_exp_lt (by norm_num [N0])).2 e
 have b:log (N0:ℝ)<251/25:=(log_lt_iff_lt_exp (by norm_num [N0])).2 (by
  rw [N0,show (251/25:ℝ) = ↑(10:ℕ)*1+1/25 by norm_num,exp_add,exp_nat_mul]
  exact (by norm_num:(22684:ℝ)<(2718/1000)^10*(26/25)).trans (mul_lt_mul_of_pos'
   (pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]:(2718/1000:ℝ)< exp 1) (by norm_num) (by decide))
   (by linarith [add_one_lt_exp (by norm_num:(1/25:ℝ)≠0)]) (by norm_num) (by positivity)))
 have f : ⌊log (N0:ℝ)^2⌋₊ = 100:=(Nat.floor_eq_iff (by positivity)).2 ⟨by norm_num;nlinarith,by norm_num;nlinarith⟩
 exact ⟨⟨11342,rfl⟩,e,by simp [kFun,f],a,b⟩
private def l1_b (n d:ℕ):ℕ→Bool | 0=>true | k+1=>if n< d*d then true else (Nat.mod n d != 0)&&l1_b n (d+1) k
private theorem l1_p {n:ℕ} (h:n.Prime):∀ d k,2≤ d→l1_b n d k=true:=by
 intro d k;induction k generalizing d with
 | zero=>intro _;rfl
 | succ k i =>
  intro _;unfold l1_b;split_ifs
  · rfl
  · refine Bool.and_eq_true_iff.2 ⟨bne_iff_ne.2 fun m=>?_,i _ (by omega)⟩
    rcases h.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero m) with rfl | rfl<;>nlinarith
private theorem l1_s {n m:ℕ} (q:m*m≤ n):∀ {d k},l1_b n d k=true→d≤ m→m< d+k→¬m∣n:=by
 intro d k;induction k generalizing d with
 | zero=>omega
 | succ k i =>
  intro h _ _;unfold l1_b at h;by_cases e:m=d
  · subst e;rw [ite_eq_right (by omega),Bool.and_eq_true_iff,bne_iff_ne] at h;exact fun v=>h.1 (Nat.mod_eq_zero_of_dvd v)
  · split_ifs at h
    · nlinarith [Nat.mul_lt_mul_of_lt_of_lt (by omega:d< m) (by omega:d< m)]
    · exact i (Bool.and_eq_true_iff.1 h).2 (by omega) (by omega)
private def l1_o (n:ℕ):Bool:=decide (2< n)&&l1_b n 2 45
private theorem l1_i {n:ℕ} (hn:n<2000):l1_o n=true↔n.Prime∧2< n:=by
 simp only [l1_o,Bool.and_eq_true_iff,decide_eq_true_eq];refine ⟨fun ⟨a,b⟩ => ⟨?_,a⟩,fun ⟨p,a⟩ => ⟨a,l1_p p 2 45 le_rfl⟩⟩
 by_contra h;have q:n.minFac*n.minFac≤ n:=by simpa [sq] using Nat.minFac_sq_le_self (by omega) h
 exact l1_s q b (Nat.minFac_prime (by omega)).two_le (by nlinarith) n.minFac_dvd
private def l1_W:ℕ:=2^60
private noncomputable def l1_S:ℝ:=(l1_W:ℝ)
private def l1_t:ℕ→ℕ | 0=>l1_W | n+1=>if l1_o n then l1_t n*((n - 1)^2 - 1)/(n - 1)^2 else l1_t n
private theorem l1_u (n:ℕ):0≤ twin n∧twin n≤1:=by
 unfold twin;split_ifs with h
 · have:(2:ℝ)< n:=by exact_mod_cast h.2
   exact ⟨sub_nonneg.2 (div_le_one_of_le₀ (by nlinarith) (by positivity)),sub_le_self _ (by positivity)⟩
 · norm_num
private theorem l1_r {m:ℕ} (hm:m≤2000):(l1_t m:ℝ)≤ l1_S*∏ n∈range m,twin n∧l1_S*∏ n∈range m,twin n≤(l1_t m+m:ℕ):=by
 induction m with
 | zero=>simp [l1_t,l1_S]
 | succ k ih =>
  obtain ⟨l,u⟩:=ih (by omega);push_cast at u ⊢;rw [prod_range_succ,← mul_assoc,l1_t];set P:=l1_S*∏ n∈range k,twin n
  by_cases b:l1_o k=true
  · rw [ite_eq_left b];have hk:=(l1_i (by omega)).1 b;set D:=(k - 1)^2;set M:=D - 1;set q:=l1_t k*M/D;set X:=P*twin k
    have d:0< D:=pow_pos (by omega) 2;have:(0:ℝ)< D:=by exact_mod_cast d
    have:X*D=P*M:=by
     dsimp [X];rw [mul_assoc,twin,ite_eq_left hk,show ((k:ℝ) - 1)^2=D by simp [D,Nat.cast_sub (by omega:1≤ k)],show (M:ℝ)=D - 1 by simp [M,Nat.cast_sub d]];congr 1;field_simp
    have:(q:ℝ)*D≤(l1_t k:ℝ)*M:=by exact_mod_cast Nat.div_mul_le_self _ _
    have:(l1_t k:ℝ)*M≤(D:ℝ)*(q+1):=by exact_mod_cast (Nat.lt_mul_div_succ _ d).le
    have:(M:ℝ)≤ D:=by exact_mod_cast Nat.sub_le D 1
    exact ⟨by nlinarith [(by positivity:(0:ℝ)≤ M)],by nlinarith [(by positivity:(0:ℝ)≤ M),(by positivity:(0:ℝ)≤ k)]⟩
  · simp only [Bool.eq_false_iff.2 b,Bool.false_eq_true,↓reduceIte]
    rw [show twin k=1 by unfold twin;exact ite_eq_right fun h=>b ((l1_i (by omega)).2 h),mul_one];exact ⟨l,by linarith⟩
private theorem l1_l (k:ℕ):(1998:ℝ)/1999*((1999+k)/(1998+k))≤ ∏ j∈range k,twin (2000+j):=by
 induction k with
 | zero=>norm_num
 | succ m ih =>
  rw [prod_range_succ];set a:ℝ:=1999+m;have:0< a:=by dsimp [a];positivity
  have h:1 - 1/a^2≤ twin (2000+m):=by
   unfold twin;split_ifs
   · rw [show ((2000+m:ℕ):ℝ) - 1=a by dsimp [a];push_cast;ring]
   · linarith [one_div_nonneg.2 (sq_nonneg a)]
  exact (le_of_eq (by dsimp [a];push_cast;field_simp;ring)).trans (mul_le_mul ih h
   (sub_nonneg.2 (div_le_one_of_le₀ (by dsimp [a];nlinarith [(by positivity:(0:ℝ)≤ m)]) (sq_nonneg a))) ((by positivity:(0:ℝ)≤ _).trans ih))
private theorem l1_q:(decide (145411897680*l1_W<220259520000*l1_t 2000)&&
 decide (110240000*(l1_t 2000+2000)<72785160*l1_W))=true:=by decide +kernel
theorem sigma_bounds :
    (13584 / 10000 : ℝ) < LiLiuCore.sigma LiLiuCore.N0 ∧
    LiLiuCore.sigma LiLiuCore.N0 < (13592 / 10000 : ℝ) := by
 let F (s:Finset ℕ):ℝ:=∏ i∈s,twin i
 have a:Antitone F:=prod_anti_set_of_le_one₀ (fun n=>(l1_u n).1) (fun n=>(l1_u n).2)
 have b:BddBelow (Set.range F):=⟨0,fun _ ⟨s,h⟩ => h ▸ prod_nonneg fun n _ => (l1_u n).1⟩
 have p:HasProd twin (⨅ s,F s):=tendsto_atTop_ciInf a b
 have f:N0.primeFactors.filter (2< ·)={53,107}:=by
  rw [show N0=2*(2*(53*107)) from rfl];repeat rw [Nat.primeFactors_mul (by decide) (by decide)]
  rw [Nat.Prime.primeFactors Nat.prime_two,Nat.Prime.primeFactors (by decide),Nat.Prime.primeFactors (by decide)];decide
 rw [sigma,p.tprod_eq,f,prod_pair (by decide)];obtain ⟨l,u⟩:=l1_r le_rfl;have s:0< l1_S:=by unfold l1_S l1_W;positivity
 have lo:(l1_t 2000:ℝ)/l1_S≤ F (range 2000):=(div_le_iff₀ s).2 (by rw [mul_comm];exact l)
 have hi:F (range 2000)≤((l1_t 2000+2000:ℕ):ℝ)/l1_S:=(le_div_iff₀ s).2 (by rw [mul_comm];exact u)
 have tH:=(ciInf_le b (range 2000)).trans hi;push_cast at tH
 have tL:(l1_t 2000:ℝ)/l1_S*(1998/1999)≤ ⨅ s,F s:=le_ciInf fun x=>by
  let k:=x.sup id+1
  have t:=(le_mul_of_one_le_right (by norm_num:(0:ℝ)≤1998/1999) ((le_div_iff₀ (by positivity)).2 (by linarith [(by positivity:(0:ℝ)≤ k)]))).trans (l1_l k)
  exact (mul_le_mul lo t (by norm_num) (prod_nonneg fun n _ => (l1_u n).1)).trans
   ((prod_range_add twin 2000 k).symm.le.trans (a fun n h=>mem_range.2 (by have:n≤ x.sup id:=le_sup (f:=id) h;omega)))
 have c1:145411897680*l1_S<220259520000*(l1_t 2000:ℝ):=by unfold l1_S;exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.1 l1_q).1
 have c2:110240000*((l1_t 2000:ℝ)+2000)<72785160*l1_S:=by unfold l1_S;exact_mod_cast of_decide_eq_true (Bool.and_eq_true_iff.1 l1_q).2
 generalize (l1_t 2000:ℝ)=L,(⨅ x,F x)=P at c1 c2 tL tH ⊢
 rw [show (((53:ℕ):ℝ) - 1)/(((53:ℕ):ℝ) - 2)*((((107:ℕ):ℝ) - 1)/(((107:ℕ):ℝ) - 2))=5512/5355 by norm_num]
 exact ⟨(show (13584/10000:ℝ)<2*(L/l1_S*(1998/1999))*(5512/5355) from (div_lt_iff₀ (by norm_num)).2 (by field_simp;linarith)).trans_le (by linarith),
  (show _≤2*((L+2000)/l1_S)*(5512/5355) by linarith).trans_lt ((lt_div_iff₀ (by norm_num)).2 (by field_simp;linarith))⟩
private theorem l1_d:ContDiff ℝ (⊤ : ℕ∞) rho:=by
 suffices h:rho=fun u=>expNegInvGlue u*expNegInvGlue (1 - u) from h ▸ expNegInvGlue.contDiff.mul (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))
 ext u;unfold rho;by_cases h:0< u∧u<1
 · rw [ite_eq_left h,expNegInvGlue,ite_eq_right (not_le.2 h.1),expNegInvGlue,ite_eq_right (not_le.2 (by linarith)),← exp_add]
   congr 1;have:=h.1.ne';have:1 - u≠0:=by linarith
   field_simp;ring
 · rw [ite_eq_right h];rcases le_or_gt u 0 with g | g
   · rw [expNegInvGlue.zero_of_nonpos g,zero_mul]
   · rw [expNegInvGlue.zero_of_nonpos (show 1 - u≤0 by linarith [not_lt.1 fun x=>h ⟨g,x⟩]),mul_zero]
private theorem l1_g {f:ℝ→ℝ} (c:Continuous f) (s:∀ u∉Set.Icc (0:ℝ) 1,f u=0):Integrable fun u=>f u^2 :=
 (c.pow 2).integrable_of_hasCompactSupport (.of_support_subset_isCompact (isCompact_Icc (a:=0) (b:=1)) fun u h=>by by_contra n;exact h (by simp [s u n]))
private theorem l1_j:Integrable fun u:ℝ => rho u^2:=l1_g l1_d.continuous fun _ n=>by unfold rho;exact ite_eq_right fun g=>n ⟨g.1.le,g.2.le⟩
private theorem l1_k {u:ℝ} (h:0< u∧u<1):rho u^2=exp (-2/(u*(1 - u))):=by rw [rho,ite_eq_left h,← exp_nat_mul];congr 1;ring
private theorem l1_m:exp (-25/3)/5≤ mass:=by
 have i:=setIntegral_ge_of_const_le_real (μ:=volume) (f:=fun u:ℝ => rho u^2) (c:=exp (-25/3)) (s:=Set.Icc (2/5:ℝ) (3/5))
  measurableSet_Icc isCompact_Icc.measure_lt_top.ne (fun u h=>(exp_le_exp.2 ((le_div_iff₀ (mul_pos (by linarith [h.1]) (by linarith [h.2]))).2
   (by nlinarith [h.1,h.2]))).trans_eq (l1_k ⟨by linarith [h.1],by linarith [h.2]⟩).symm) l1_j.integrableOn
 rw [volume_real_Icc_of_le (by norm_num)] at i;unfold mass;linarith [setIntegral_le_integral (s:=Set.Icc (2/5:ℝ) (3/5)) l1_j (ae_of_all _ fun _ => sq_nonneg _)]
private theorem l1_e:exp (-5)≤1/32:=by
 rw [exp_neg,← one_div];refine one_div_le_one_div_of_le (by norm_num) ?_
 simpa [← exp_nat_mul] using (by norm_num:(32:ℝ)≤2^5).trans (pow_le_pow_left₀ (by norm_num) exp_one_gt_two.le 5)
private def l1_c (f:ℕ→ℕ):ℕ→ℕ→ℕ | 0,a=>f a | d+1,a=>l1_c f d a+l1_c f d (a+2^d)
private theorem l1_f (f:ℕ→ℕ) (d a:ℕ):l1_c f d a = ∑ x∈Ico a (a+2^d),f x:=by
 induction d generalizing a with
 | zero=>simp [l1_c,Nat.Ico_succ_singleton]
 | succ d i=>rw [l1_c,i,i,sum_Ico_consecutive f (Nat.le_add_right a _) (Nat.le_add_right _ _),pow_succ,Nat.mul_two,Nat.add_assoc]
private def l1_x (p x:ℕ):ℕ:=if Nat.blt x p&&(Nat.mod (x^3+1) p==Nat.mod (4*x) p) then 1 else 0
private theorem l1_y (p:ℕ) (h:p≤2^14):l1_c (l1_x p) 14 0=rootCount p:=by
 rw [rootCount,l1_f,Nat.zero_add,Nat.Ico_zero_eq_range];simp_rw [l1_x,Bool.and_eq_true_iff,Nat.blt_eq,beq_iff_eq,← card_filter]
 apply congrArg Finset.card;ext x;simp only [mem_filter,mem_range];exact ⟨fun g=>g.2,fun g=>⟨g.1.trans_le h,g⟩⟩
private def l1_z (p:ℕ):ℕ :=
 if Nat.blt 14177 p||(p==8753||p==9221||p==9497||p==13187) then 0
 else if l1_b p 2 118&&l1_b (22684 - p) 2 118 then (if l1_c (l1_x p) 14 0==3 then 1 else 0) else 0
private abbrev l1_P (d a:ℕ):Prop:=l1_c l1_z d a=0
private theorem l1_0:l1_P 9 8507:=by decide +kernel
private theorem l1_1:l1_P 9 9019:=by decide +kernel
private theorem l1_2:l1_P 9 9531:=by decide +kernel
private theorem l1_3:l1_P 9 10043:=by decide +kernel
private theorem l1_4:l1_P 9 10555:=by decide +kernel
private theorem l1_5:l1_P 9 11067:=by decide +kernel
private theorem l1_6:l1_P 9 11579:=by decide +kernel
private theorem l1_7:l1_P 9 12091:=by decide +kernel
private theorem l1_8:l1_P 9 12603:=by decide +kernel
private theorem l1_9:l1_P 9 13115:=by decide +kernel
private theorem l1_a:l1_P 9 13627:=by decide +kernel
private theorem l1_v:l1_P 9 14139:=by decide +kernel
private theorem l1_n:l1_P 11 14651:=by decide +kernel
theorem splitMass_lt_sigma_div_12 :
    LiLiuCore.splitMass LiLiuCore.N0 < LiLiuCore.sigma LiLiuCore.N0 / 12 := by
 let F:Finset ℕ:={8753,9221,9497,13187}
 let T (p:ℕ):ℝ:=fBump ((p:ℝ)/N0)^2*theta p*theta (N0 - p)
 let S:=(Ico 1 N0).filter fun p=>Nat.Coprime p N0∧p≠229∧rootCount p=3
 have B {m:ℕ} (h:m≤ N0):0≤ theta m∧theta m≤251/25:=by
  unfold theta;split_ifs with g
  · exact ⟨log_nonneg (by exact_mod_cast g.pos),(log_le_log (by exact_mod_cast g.pos) (by exact_mod_cast h)).trans witness_basic.2.2.2.2.le⟩
  · norm_num
 have M:∀ p∈S,T p≠0→p∈F:=by
  have st {d a b:ℕ} (x:l1_P d a) (y:l1_P d b) (e:a+2^d=b:=by norm_num):l1_P (d+1) a:=by unfold l1_P at*;rw [l1_c,e,x,y]
  have h0:l1_c l1_z 13 8507=0:=st (st (st (st l1_0 l1_1) (st l1_2 l1_3)) (st (st l1_4 l1_5) (st l1_6 l1_7))) (st (st (st l1_8 l1_9) (st l1_a l1_v)) l1_n)
  have hz:=sum_eq_zero_iff.1 (l1_f l1_z 13 8507 ▸ h0)
  intro p hp n;by_contra hF
  have s:0<4*((p:ℝ)/22684) - 3/2∧4*((p:ℝ)/22684) - 3/2<1:=by
   by_contra h;exact n (by dsimp [T,N0];unfold fBump rho;rw [ite_eq_right h];ring)
  have:8506< p:=by exact_mod_cast (by linarith:(8506:ℝ)< p)
  have:p<14178:=by exact_mod_cast (by linarith:(p:ℝ)<14178)
  have tp:p.Prime:=by by_contra h;exact n (by simp [T,theta,h])
  have tq:(22684 - p).Prime:=by by_contra h;exact n (by simp [T,N0,theta,h])
  have hc:=hz p (mem_Ico.2 ⟨by omega,by omega⟩);unfold l1_z at hc
  have hb:Nat.blt 14177 p=false:=Bool.eq_false_iff.2 fun h=>by have:=Nat.blt_eq.mp h;omega
  simp only [F,mem_insert,mem_singleton,not_or] at hF
  simp [hb,hF,l1_p tp 2 118 le_rfl,l1_p tq 2 118 le_rfl,(l1_y p (by omega)).trans (mem_filter.1 hp).2.2.2] at hc
 have mp:0< mass/4:=by linarith [l1_m,exp_pos (-25/3)]
 have K:∀ p∈F,0≤ T p∧T p≤63001/1000:=fun p hp=>by
  obtain ⟨le,he⟩ : p≤ N0∧rho (4*((p:ℝ)/N0) - 3/2)^2≤ exp (-5 + -25/3):=by
   simp only [F,mem_insert,mem_singleton] at hp
   rcases hp with rfl | rfl | rfl | rfl<;>refine ⟨by decide,(l1_k (by norm_num [N0])).trans_le (exp_le_exp.2 (by norm_num [N0]))⟩
  obtain ⟨a0,a1⟩:=B le;obtain ⟨b0,b1⟩:=B (Nat.sub_le N0 p)
  have fb:fBump ((p:ℝ)/N0)^2≤5/8:=by
   rw [fBump,div_pow,sq_sqrt mp.le,div_le_iff₀ mp];rw [exp_add] at he
   linarith [mul_le_mul l1_e (show exp (-25/3)≤5*mass by linarith [l1_m]) (exp_pos _).le (by norm_num)]
  exact ⟨by positivity,(mul_le_mul (mul_le_mul fb a1 a0 (by norm_num)) b1 b0 (by norm_num)).trans_eq (by norm_num)⟩
 have sm:splitMass N0≤4*(63001/1000)/(N0:ℝ):=div_le_div_of_nonneg_right
  ((show ∑ p∈S,T p≤ ∑ p∈F,T p by rw [← sum_filter_of_ne M];exact sum_le_sum_of_subset_of_nonneg (fun _ h=>(mem_filter.1 h).2) fun p h _ => (K p h).1).trans
   ((sum_le_sum fun p h=>(K p h).2).trans_eq (by norm_num [F]))) (Nat.cast_nonneg _)
 have sg:=sigma_bounds.1
 generalize splitMass N0=x at sm ⊢;generalize sigma N0=y at sg ⊢;unfold N0 at sm;linarith
private noncomputable def l1_V (u:ℝ):ℝ := -(u^2)⁻¹ + ((1 - u)^2)⁻¹
private noncomputable def l1_G (u:ℝ):ℝ:=(2/u^3+2/(1 - u)^3 - 2*l1_V u^2)*rho u^2
private theorem l1_D {u:ℝ} (h:0< u∧u<1):deriv rho u = -l1_V u*rho u∧HasDerivAt (fun v=>l1_V v*rho v^2) (l1_G u) u:=by
 have h1:=h.1.ne';have h2:1 - u≠0:=by linarith
 have s:HasDerivAt (fun v:ℝ => 1 - v) (-1) u:=by simpa using (hasDerivAt_id u).const_sub (1:ℝ)
 have a:HasDerivAt (fun v:ℝ => -(v⁻¹ + (1 - v)⁻¹)) (-l1_V u) u:=by unfold l1_V;convert ((hasDerivAt_inv h1).add (s.inv h2)).neg using 1;ring
 have q {v:ℝ} (g:0< v∧v<1):rho v=exp (-(v⁻¹ + (1 - v)⁻¹)):=by
  rw [rho,ite_eq_left g];congr 1;have:=g.1.ne';have:1 - v≠0:=by linarith
  field_simp;ring
 have r:HasDerivAt rho (-l1_V u*rho u) u:=(a.exp.congr_of_eventuallyEq (by filter_upwards [isOpen_Ioo.mem_nhds h] with v g;exact q g)).congr_deriv (by rw [q h,mul_comm])
 have v:HasDerivAt l1_V (2/u^3+2/(1 - u)^3) u:=by
  unfold l1_V;convert (((hasDerivAt_pow 2 u).inv (pow_ne_zero 2 h1)).neg).add ((s.pow 2).inv (pow_ne_zero 2 h2)) using 1;dsimp only [Pi.pow_apply];push_cast;field_simp
 have w:HasDerivAt (fun v=>rho v^2) (-2*l1_V u*rho u^2) u:=by convert r.pow 2 using 1;push_cast;ring
 exact ⟨r.deriv,by unfold l1_G;convert v.mul w using 1;ring⟩
theorem threshold_lt_inv_27000 :
    LiLiuCore.sigma LiLiuCore.N0 / (4 * Real.sqrt (LiLiuCore.U 100)) <
      LiLiuCore.sigma LiLiuCore.N0 / 27000 := by
 have er:(31/2:ℝ)*mass≤ energy:=by
  have ml:=l1_m
  have di:=l1_g ((l1_d.of_le (by norm_num)).continuous_deriv le_rfl) fun u n=>by
   have z:rho =ᶠ[𝓝 u] fun _ => (0:ℝ):=Filter.eventually_of_mem (isClosed_Icc.isOpen_compl.mem_nhds n) fun _ v=>ite_eq_right fun g=>v ⟨g.1.le,g.2.le⟩
   simpa using z.deriv.self_of_nhds
  have m0:mass = ∫ u in (0:ℝ)..1,rho u^2:=by
   rw [mass,integral_of_le zero_le_one,setIntegral_eq_integral_of_forall_compl_eq_zero fun u h=>by simp [rho,show ¬(0< u∧u<1) from fun g=>h ⟨g.1,g.2.le⟩]]
  have ed {u:ℝ} (w:u≤1/20∨19/20≤ u):rho u^2≤ exp (-40):=by
   by_cases h:0< u∧u<1
   · rw [l1_k h];refine exp_le_exp.2 ((div_le_iff₀ (mul_pos h.1 (sub_pos.2 h.2))).2 ?_);rcases w with _ | _<;>nlinarith
   · simp [rho,h,(exp_pos _).le]
  have E:exp (-40)≤(1/32)^6*exp (-25/3):=(exp_le_exp.2 (by norm_num:(-40:ℝ)≤ ↑(6:ℕ)*(-5) + -25/3)).trans (by rw [exp_add,exp_nat_mul];gcongr;exact l1_e)
  have ri (a b:ℝ):=l1_j.intervalIntegrable (a:=a) (b:=b)
  have tl {a b:ℝ} (o:a≤ b) (w:∀ u∈Set.Icc a b,u≤1/20∨19/20≤ u) : ∫ u in a..b,rho u^2≤(b - a)*exp (-40) :=
   (integral_mono_on o (ri _ _) intervalIntegrable_const fun u h=>ed (w u h)).trans_eq (by simp)
  have Gi:IntervalIntegrable l1_G volume (1/20) (19/20):=ContinuousOn.intervalIntegrable fun u h=>by
   rw [Set.uIcc_of_le (by norm_num)] at h
   have u0:u≠0:=by linarith [h.1]
   have u1:1 - u≠0:=by linarith [h.2]
   have i:ContinuousAt (fun v:ℝ => v) u:=continuousAt_id;have b:ContinuousAt (fun v:ℝ => 1 - v) u:=continuousAt_const.sub i
   exact (((continuousAt_const.div (i.pow 3) (pow_ne_zero 3 u0)).add (continuousAt_const.div (b.pow 3) (pow_ne_zero 3 u1))).sub
    (continuousAt_const.mul ((((i.pow 2).inv₀ (pow_ne_zero 2 u0)).neg.add ((b.pow 2).inv₀ (pow_ne_zero 2 u1))).pow 2))).mul (l1_d.continuous.pow 2).continuousAt |>.continuousWithinAt
  have d2:=di.intervalIntegrable (a:=1/20) (b:=19/20)
  have mo:=integral_mono_on (by norm_num:(1/20:ℝ)≤19/20) (((ri _ _).const_mul 32).sub (d2.const_mul 2)) Gi fun u h=>by
   have g:0< u∧u<1:=⟨by linarith [h.1],by linarith [h.2]⟩;rw [(l1_D g).1];unfold l1_G
   have:32≤2/u^3+2/(1 - u)^3:=by
    have t:u*(1 - u)≤1/4:=by nlinarith [sq_nonneg (2*u - 1)]
    have:(u*(1 - u))^3≤(1/4)^3:=pow_le_pow_left₀ (by nlinarith) t 3
    have:=g.1;have:0<1 - u:=sub_pos.2 g.2;rw [div_add_div _ _ (by positivity) (by positivity),le_div_iff₀ (by positivity)];nlinarith
   nlinarith [sq_nonneg (rho u)]
  rw [integral_eq_sub_of_hasDerivAt (f:=fun v=>l1_V v*rho v^2) (fun u h=>by rw [Set.uIcc_of_le (by norm_num)] at h;exact (l1_D ⟨by linarith [h.1],by linarith [h.2]⟩).2) Gi,
   integral_sub ((ri _ _).const_mul 32) (d2.const_mul 2),intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
   show l1_V (19/20)=144000/361 by norm_num [l1_V],show l1_V (1/20) = -144000/361 by norm_num [l1_V]] at mo
  have eg : ∫ u in (1/20:ℝ)..(19/20),deriv rho u^2≤ energy:=by rw [energy,integral_of_le (by norm_num)];exact setIntegral_le_integral di (ae_of_all _ fun _ => sq_nonneg _)
  norm_num only [one_div,inv_pow] at E
  linarith [integral_add_adjacent_intervals (ri 0 (1/20)) (ri (1/20) (19/20)),integral_add_adjacent_intervals (ri 0 (19/20)) (ri (19/20) 1),
   tl (by norm_num:(0:ℝ)≤1/20) fun _ h => .inl h.2,tl (by norm_num:(19/20:ℝ)≤1) fun _ h => .inr h.1,
   ed (u:=19/20) (.inr le_rfl),ed (u:=1/20) (.inl le_rfl),exp_pos (-40),exp_pos (-25/3)]
 have em:(31/2:ℝ)≤ energy/mass:=(le_div_iff₀ (lt_of_lt_of_le (by positivity) l1_m)).2 er
 have e2:(2718/1000:ℝ)^2< exp 2:=(pow_lt_pow_left₀ (by linarith [exp_one_gt_d9]:(2718/1000:ℝ)< exp 1) (by norm_num) (by decide)).trans_eq (by simp [← exp_nat_mul])
 have hU:(27000:ℝ)^2<16*U 100:=by
  have:U 100*(2*Real.pi)=exp 2*(1+256*100^2*(energy/mass)):=by unfold U;have:=Real.pi_pos.ne';push_cast;field_simp
  nlinarith [Real.pi_lt_d4,Real.pi_pos]
 have:(27000:ℝ)^2<(4*sqrt (U 100))^2:=by rw [mul_pow,sq_sqrt (by linarith)];linarith
 exact div_lt_div_of_pos_left ((by norm_num:(0:ℝ)<13584/10000).trans sigma_bounds.1) (by norm_num) (by nlinarith [sqrt_nonneg (U 100)])
private theorem l1_w (u:ℝ):normWeight u=((N0:ℝ)*u)^(2*alpha N0)/(2*Real.pi*(1+((N0:ℝ)*u)^(-2*(beta - alpha N0)))):=rfl
private theorem l1_M {u v:ℝ} (hu:0< u) (hv:u≤ v):normWeight u≤ normWeight v:=by
 rw [l1_w,l1_w];have h1:=witness_basic.2.2.2.1;have np:(0:ℝ)< N0:=by norm_num [N0]
 have nu:=mul_pos np hu;have hN:=mul_le_mul_of_nonneg_left hv np.le;have nv:=nu.trans_le hN
 have ba:-2*(beta - alpha N0)≤0:=by unfold beta alpha;linarith [div_lt_div_of_pos_left one_pos (by norm_num:(0:ℝ)<10) h1]
 exact div_le_div₀ (rpow_nonneg nv.le _) (rpow_le_rpow nu.le hN (by unfold alpha;exact mul_nonneg zero_le_two (div_nonneg zero_le_one (by linarith))))
  (mul_pos (by positivity) (by linarith [rpow_pos_of_pos nv (-2*(beta - alpha N0))]))
  (mul_le_mul_of_nonneg_left (by linarith [rpow_le_rpow_of_nonpos nu hN ba]) (by positivity))
private def l1_L:List (ℕ×ℕ×ℕ×ℕ) :=
 [(6,187,2900,8238),(15,230,3481,7863),(30,268,3996,7591),(60,312,4588,7329),(120,363,5267,7075),(250,427,6096,6816),
  (500,497,6999,6580),(1000,578,8035,6353),(1500,632,8711,6223),(2250,691,9444,6096),(3000,735,10001,6008)]
private def l1_O:ℕ×ℕ×ℕ×ℕ→Bool | (a,c,m,p)=>decide (6≤ a∧a≤3000∧0< m∧0< p∧
 a^50*10000^251≤ m^251*3000^50∧p^1004*(22684*a)^51≤10000^1004*3000^51∧
 738915489*m≤628318*(10000+p)*c)
private theorem l1_C:l1_L.all l1_O=true:=by decide +kernel
private theorem l1_B {t:ℕ×ℕ×ℕ×ℕ} (h:l1_O t=true):normWeight ((t.1:ℝ)/3000)≤(t.2.1:ℝ)/1000:=by
 rcases t with ⟨a,c,m,p⟩;dsimp only;unfold normWeight;rcases of_decide_eq_true h with ⟨lo,hi,m0,p0,c1,c2,c3⟩
 obtain ⟨_,_,_,l0,l9⟩:=witness_basic;have:0< a:=by omega
 let x:ℝ:=(a:ℝ)/3000;let r:ℝ:=(m:ℝ)/10000;let s:ℝ:=(p:ℝ)/10000;let z:=(N0:ℝ)*x
 have ⟨xp,rp,sp,np⟩ : 0< x∧0< r∧0< s∧(0:ℝ)< N0:=⟨by positivity,by positivity,by positivity,by norm_num [N0]⟩
 have zp:=mul_pos np xp;have lp:0< log (N0:ℝ):=by linarith
 have x1:x≤1:=(div_le_one (by norm_num)).2 (by exact_mod_cast hi)
 have z1:1≤ z:=by dsimp [z,x,N0];linarith [show (6:ℝ)≤ a by exact_mod_cast lo]
 have hn:z^(2*alpha N0)≤(27183/10000:ℝ)^2*r:=by
  have l1:=log_le_log (pow_pos xp 50) (show x^50≤ r^251 by rw [div_pow,div_pow,div_le_div_iff₀ (by positivity) (by positivity)];exact_mod_cast c1)
  simp only [log_pow,Nat.cast_ofNat] at l1
  have h2a:(50/251:ℝ)≤2*alpha N0:=by rw [alpha,mul_one_div,div_le_div_iff₀ (by norm_num) lp];linarith
  rw [rpow_def_of_pos zp,log_mul np.ne' xp.ne',add_mul,show log (N0:ℝ)*(2*alpha N0)=2 by rw [alpha];have:=lp.ne';field_simp]
  refine (exp_le_exp.2 (show _≤(2:ℝ)+log r by linarith [mul_le_mul_of_nonpos_left h2a (log_nonpos xp.le x1)])).trans ?_
  rw [exp_add,exp_log rp,show exp 2=exp 1^2 by simp [← exp_nat_mul]];gcongr;linarith [exp_one_lt_d9]
 set e2 := -2*(beta - alpha N0)
 have hs:s≤ z^e2:=by
  have l2:=log_le_log (by positivity) (show s^1004*z^51≤1 by
   dsimp [s,z,x,N0];rw [← mul_div_assoc,div_pow,div_pow,← mul_div_mul_comm,div_le_one (by positivity)];exact_mod_cast c2)
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,log_one] at l2;norm_num at l2
  have eg:-(51/1004:ℝ)≤ e2:=by dsimp [e2,beta,alpha];linarith [show (25/251:ℝ)≤1/log (N0:ℝ) by rw [div_le_div_iff₀ (by norm_num) lp];linarith]
  rw [← exp_log sp,rpow_def_of_pos zp];exact exp_le_exp.2 (by linarith [mul_le_mul_of_nonneg_left eg (log_nonneg z1)])
 refine (div_le_div₀ (by positivity) hn (by positivity)
  (mul_le_mul (by linarith [Real.pi_gt_d6]:2*(314159/100000)≤2*Real.pi) (by linarith:1+s≤1+z^e2) (by positivity) (by positivity))).trans ?_
 have h3:(738915489:ℝ)*m≤628318*(10000+p)*c:=by exact_mod_cast c3
 dsimp [r,s];rw [div_le_iff₀ (by positivity)];ring_nf at h3 ⊢;linarith
theorem normWeight_le_stepCap {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1)
    {q : ℚ} (hq : u ≤ (q : ℝ)) (_hq1 : q ≤ 1) :
    LiLiuCore.normWeight u ≤ (LiLiuCore.stepCapQ q : ℝ) := by
 have K:∀ p∈stepBps,normWeight (p.1:ℝ)≤ p.2:=by
  have c:=l1_C;simp only [l1_L,List.all_cons,Bool.and_eq_true_iff] at c
  intro p h;simp only [stepBps,List.mem_cons] at h
  repeat (obtain ⟨x,c⟩ : _∧_:=c;rcases h with rfl | h;· have:=l1_B x;norm_num at this ⊢;exact this)
  cases h
 unfold stepCapQ;generalize hf:stepBps.find? (fun p=>decide (q≤ p.1))=r
 cases r with
 | some p=>have hfp:=List.find?_some hf;exact (l1_M hu0 (hq.trans (by exact_mod_cast decide_eq_true_eq.mp hfp))).trans (K p (List.mem_of_find?_eq_some hf))
 | none=>exact (l1_M hu0 hu1).trans (by simpa using K (1,147/200) (by simp [stepBps]))
theorem normWeight_nonneg_and_bounded :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ LiLiuCore.normWeight u ∧ LiLiuCore.normWeight u ≤ 1 := by
 intro u hu;refine ⟨?_,(normWeight_le_stepCap hu.1 hu.2.le (q:=1) (by simpa using hu.2.le) le_rfl).trans (by norm_num [stepCapQ,stepBps])⟩
 rw [l1_w];have h:0<(N0:ℝ)*u:=mul_pos (by norm_num [N0]) hu.1
 exact div_nonneg (rpow_nonneg h.le _) (mul_nonneg (by positivity) (by linarith [rpow_nonneg h.le (-2*(beta - alpha N0))]))
end LiLiuTrack1

namespace LiLiuTrack2
private def l2_m:ℕ:=2^60
private def l2_g:ℤ:=l2_m
private def l2_l:ℤ:=l2_g*l2_g
private def l2_aE:List ℕ:=[2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,139,149]
private def l2_aX (q:ℕ):Bool:=decide (150 < q∨q<2∨q∈l2_aE)||[2,3,5,7,11].any fun d=>decide (d < q∧q % d=0)
private def l2_ad (m:ℕ):Bool:=decide (2<=m)&&l2_aE.all fun p=>decide (m < p*p∨m % p≠0)
private def l2_2 (p:ℕ):ℕ->ℕ->ℕ->ℕ×ℕ
 | 0,a,b=>(a,b)
 | k+1,a,b=>if b % p=0 then l2_2 p k (a*p) (b/p) else(a,b)
private def l2_ap (m:ℕ):Bool:=if m<=1 then true else l2_aE.any fun p=>if m % p=0 then let z:=l2_2 p 16 1 m;decide (2<=z.1∧2<=z.2∧Nat.Coprime z.1 z.2) else false
private def l2_aY (a:ℕ):ℕ->ℕ->List ℕ
 | 0,_=>[a]
 | k+1,m=>a::l2_aY (a+2*(m % 136)) k (m/136)
private def l2_6:List ℕ:=l2_aY 5 187 42581171912347004564877570650208321032152712378444100417068766354855508961359337100937200268357459601024965484679903133401626598238373214102538939951598061531700569705477988320924218079394006918922359358711364140917081027409466113483389293800452366839671732057735140432388998991051542276986172087899809638999733383462843480241611910427352174191556183068512170705109004125141091267766768033282707114
private def l2_O (n:ℕ):ℕ×ℕ:=if n=243 then(3,22441) else if n=3001 then(3001,3) else if n=3125 then(5,19559) else(n,22684-n)
private def l2_az (a g s:ℕ):ℕ->List (ℕ×ℕ×ℕ)
 | 0=>[]
 | j+1=>l2_az a g s j++[(a+g*(j+1)/s,0,0)]
private def l2_aO (p:ℕ):List ℕ->List (ℕ×ℕ×ℕ)
 | []=>let g:=11342-p;if 38 < g then l2_az p g (g/38+1) (g/38) else []
 | n::r=>let g:=n-p;let b:=l2_O n;(if 38 < g then l2_az p g (g/38+1) (g/38) else [])++(n,b.1,b.2)::l2_aO n r
private def l2_L:List (ℕ×ℕ×ℕ):=l2_aO 2 l2_6
private def l2_x:List ℕ:=let k:=l2_L.map (·.1);2::k++11342::k.reverse.map (22684 - ·)++[22682]
private def l2_b (m:ℕ):ℕ:=l2_x.getD m 0
private def l2_i (k:ℕ):ℕ×ℕ×ℕ:=l2_L.getD k (0,0,0)
private def l2_ae:List ℕ->Bool
 | a::b::r=>decide (a < b)&&l2_ae (b::r)
 | _=>true
private def l2_aZ (n:ℕ):Bool:=let b:=l2_O n;let e:=if n=243∨n=3125 then(5,1) else if n=3001 then(1,9) else(1,1);decide (0 < n∧n<11342∧Nat.Coprime n 22684∧b.1^e.1=n∧b.2^e.2=22684-n∧0 < e.1∧0 < e.2)&&l2_ad b.1&&l2_ad b.2
private def l2_aq (g:ℕ->Bool):ℕ->ℕ->Bool
 | 0,a=>g a
 | d+1,a=>l2_aq g d a&&l2_aq g d (a+2^d)
private def l2_ar (n:ℕ):Bool:=decide (n=0∨11342<=n∨¬Nat.Coprime n 22684)||l2_ap n||l2_ap (22684-n)||decide (n∈l2_6)
private def l2_U (B:ℕ):ℕ:=if B<=45 then 187 else if B<=113 then 230 else if B<=226 then 268 else if B<=453 then 312 else if B<=907 then 363 else if B<=1890 then 427 else if B<=3780 then 497 else if B<=7561 then 578 else if B<=11342 then 632 else if B<=17013 then 691 else 735
private def l2_Y:ℕ:=7349616000000
private def l2_as:ℕ:=14699232000000
private def l2_af:ℤ:=5764607523035
private def l2_7 (n d:ℕ):ℤ:=((l2_m*n)/d:ℕ)
private def l2_aF (A B:ℕ):ℕ:=l2_U B*(7*A*A+4*A*B+B*B)
private def l2_aG (A B:ℕ):ℕ:=l2_U B*(A*A+4*A*B+7*B*B)
private def l2_aH (A B:ℕ):ℕ:=l2_U B*(5*A*A+14*A*B+5*B*B)
private def l2_at (A B:ℕ):ℤ:=l2_7 (l2_aF A B) (l2_Y*(B-A))
private def l2_au (A B:ℕ):ℤ:=l2_7 (l2_aG A B) (l2_Y*(B-A))
private def l2_ag (A B:ℕ):ℤ:=l2_7 (l2_aH A B) (l2_as*(B-A))
private def l2_aR (s:ℕ):ℤ:=l2_7 s 68052
private def l2_av (s:ℕ):ℤ:=l2_7 s 136104
private def l2_3 (f:ℕ->ℕ):ℕ->ℕ
 | 0=>0
 | n+1=>l2_3 f n+f n
private def l2_y (p q:ℕ):ℕ:=let u:=p-q;let v:=p+q;l2_3 (fun j=>(2*l2_m*u^(2*j+1))/((2*j+1)*v^(2*j+1))) 14
private def l2_Z:ℕ->ℕ->ℕ
 | 0,_=>0
 | f+1,n=>if n<2 then 0 else l2_Z f (n/2)+1
private def l2_aw:ℕ:=l2_y 2 1
private def l2_K (n:ℕ):ℕ:=let k:=l2_Z 15 n;k*l2_aw+l2_y n (2^k)
private def l2_ai (p1 p2:ℕ):ℤ:=if p1=0 then 0 else((l2_K p1*l2_K p2*736)/(1000*22684*l2_m):ℕ)
private def l2_G (i:ℕ):ℤ×ℤ×ℤ×ℤ:=if i=786 then let x:=l2_b 393;(l2_aR (22684-2*x)-(l2_at x 11342+l2_au 11342 (22684-x))-l2_af,l2_av (11342-x)+l2_ag 11342 (22684-x),l2_av (11342-x)+l2_ag x 11342,0) else let k:=i/2;let a:=l2_b k;let b:=l2_b (k+1);let c:=l2_b (k+2);if i % 2=0 then(-(l2_at a b+l2_au b c)-l2_af,if 0 < k then l2_av (b-a) else 0,if 0 < k then l2_ag a b else 0,0) else let t:=l2_i k;(-(l2_at (22684-c) (22684-b)+l2_au (22684-b) (22684-a))-l2_af,l2_aR (c-a)-l2_ai t.2.1 t.2.2,if 0 < k then l2_ag (22684-b) (22684-a) else 0,if 0 < k then l2_av (b-a) else 0)
private structure l2_aS where
 d1:ℤ
 d2:ℤ
 d3:ℤ
 l1:ℤ
 l2:ℤ
 l3:ℤ
 m:ℤ
 pc:ℕ
 ok:Bool
private def l2_w (s:l2_aS)(r:ℤ×ℤ×ℤ×ℤ):l2_aS:=let (a0,a1,a2,a3):=r;let c:=(a3*l2_g)/s.d3;let b:=((a2-(c*s.d3*s.m)/l2_l)*l2_g)/s.d2;let a:=((a1-(c*s.d3*s.l2)/l2_l-(b*s.d2*s.l1)/l2_l)*l2_g)/s.d1;let d:=a0-(c*c*s.d3)/l2_l-(b*b*s.d2)/l2_l-(a*a*s.d1)/l2_l;⟨d,s.d1,s.d2,a,b,c,s.l1,if decide (1152921504606<=d) then s.pc+1 else s.pc,s.ok&&decide (d≠0∧-4*l2_g<=d∧d<=4*l2_g)⟩
private def l2_d:ℕ->l2_aS
 | 0=>⟨1,1,1,0,0,0,0,0,true⟩
 | n+1=>l2_w (l2_d n) (l2_G n)
private lemma l2_k:((l2_L.length=393∧l2_x.length=789)∧(l2_ae l2_x=true∧l2_x.reverse=l2_x.map (22684 - ·)))∧((l2_x.all (·<=22684)=true∧l2_x.take 395=2::l2_L.map Prod.fst++[11342])∧(l2_b 0=2∧l2_b 394=11342∧l2_b 788=22682)):=by decide +kernel
private lemma l2_aj:((l2_L.filter (fun t=>decide (t.2.1≠0))).map (·.1)=l2_6∧l2_L.all (fun t=>decide (t.2.1=0)||decide ((t.2.1,t.2.2)=l2_O t.1))=true)∧((List.range 151).all l2_aX=true∧l2_6.all l2_aZ=true):=by decide +kernel
private lemma l2_a4:l2_aq l2_ar 14 0=true:=by decide +kernel
private lemma l2_aT:(l2_d 787).ok=true∧100<=(l2_d 787).pc∧(l2_d 1).l1=0∧(l2_d 1).l2=0∧(l2_d 1).l3=0∧(l2_d 2).l2=0∧(l2_d 2).l3=0∧(l2_d 3).l3=0:=by decide +kernel
noncomputable section
open LiLiuCore Real intervalIntegral HatSystem
open MeasureTheory hiding integral_const_mul integral_const integral_zero
open ArithmeticFunction hiding log
open scoped ArithmeticFunction
open Set (Ioo Icc Ioc InjOn)
open Finset hiding Ioo
open List (getElem_mem getElem_map all_eq_true any_eq_true)
open Nat (cast_sub cast_add cast_lt cast_pos)
open Bool (and_eq_true or_eq_true or_eq_true_iff)
private abbrev l2_a:ℝ:=(l2_g:ℝ)
private abbrev l2_E:=Fin 787->ℝ
private abbrev l2_h:=range 787
private abbrev l2_a5 (s:ℝ):=(13584/10000:ℝ) < s∧s<13592/10000
private abbrev l2_ax (y:ℕ->ℝ):=y 0=0∧y 1=0∧y 2=0
private abbrev l2_C:=@decide_eq_true_eq
private abbrev l2_v:=@sum_range_succ
private abbrev l2_M:=@List.getD_eq_getElem
private abbrev l2_Q:=@div_mul_cancel₀
private abbrev l2_N:=@sum_eq_zero
private abbrev l2_8:=@sum_add_distrib
private abbrev l2_ak:=@sum_sub_distrib
private abbrev l2_9:=@IntervalIntegrable
private abbrev l2_aI:=@mul_le_mul_of_nonneg_right
private abbrev l2_0:=@sq_nonneg
private lemma l2_s {a b}(h:a∈range b):a < b:=mem_range.mp h
private lemma l2_I {a b:ℝ}(h:|a|<=b):-b<=a∧a<=b:=abs_le.mp h
private lemma l2_j {α β:Type*} [AddCommMonoid β] {s:Finset α}{f g:α->β}(h:∀ x∈s,f x=g x):∑x∈s,f x=∑x∈s,g x:=sum_congr rfl h
private lemma l2_aJ:(0:ℝ) < l2_a∧(10:ℝ)^18<=l2_a∧1/l2_a<=1/10^18:=by
 have a:(0:ℝ) < l2_a∧(10:ℝ)^18<=l2_a:=by norm_num[l2_a,l2_g,l2_m]
 exact⟨a.1,a.2,by rw[div_le_div_iff₀ a.1 (by norm_num)];linarith⟩
private lemma l2_q (i j:ℕ)(hij:i < j:=by omega)(hj:j<789:=by omega):l2_b i < l2_b j:=by
 have f l (h:l2_ae l=true) k (hk:k+1 < l.length):l.getD k 0 < l.getD (k+1) 0:=by induction l generalizing k with | nil=>simp at hk | cons a r ih=>cases r with | nil=>simp at hk | cons b t=>cases k with | zero=>simp[l2_ae] at h;exact h.1 | succ k=>exact ih (by simp[l2_ae] at h;exact h.2) k (by simpa using hk)
 obtain⟨d,rfl⟩:∃ d,j=i+d+1:=⟨j-i-1,by omega⟩;induction d with | zero=>exact f l2_x l2_k.1.2.1 i (by rw[l2_k.1.1.2];omega) | succ d ih=>exact lt_trans (ih (by omega) (by omega)) (f l2_x l2_k.1.2.1 _ (by rw[l2_k.1.1.2];omega))
private lemma l2_T (m:ℕ)(hm:m<=788:=by omega):l2_b m+l2_b (788-m)=22684:=by
 have f (l:List ℕ) (hl:l.length=789) (hr:l.reverse=l.map (22684 - ·)) (ha:l.all (·<=22684)=true):l.getD m 0+l.getD (788-m) 0=22684:=by
  have a:m < l.length:=by{omega};have b:788-m < l.length:=by{omega};have:=all_eq_true.mp ha _ (getElem_mem a);simp at this
  have c:l.reverse[m]'(by simp[hl];omega)=l[788-m]:=by{rw[List.getElem_reverse];congr 1;omega};have d:l.reverse[m]'(by simp[hl];omega)=(l.map (22684 - ·))[m]'(by simp[hl];omega):=by{simp[hr]};simp only[getElem_map] at d;rw[l2_M _ _ a,l2_M _ _ b];omega
 exact f l2_x l2_k.1.1.2 l2_k.1.2.2 l2_k.2.1.1
private lemma l2_al (k:ℕ)(hk:k<393:=by omega):l2_b (k+1)=(l2_i k).1:=by
 have f (xs:List ℕ) (ld:List (ℕ×ℕ×ℕ)) (hx:xs.length=789) (hl:ld.length=393) (ht:xs.take 395=2::ld.map Prod.fst++[11342]):xs.getD (k+1) 0=(ld.getD k (0,0,0)).1:=by
  have h:=congrArg (fun u=>u.getD (k+1) 0) ht;rw[l2_M _ _ (by simp[hx];omega),List.getElem_take] at h;rw[l2_M _ _ (by omega),h,List.cons_append,List.getD_cons_succ,l2_M _ _ (by simp[hl];omega),List.getElem_append_left (by simp[hl];omega),getElem_map,l2_M _ _ (by omega:k < ld.length)]
 exact f l2_x l2_L l2_k.1.1.2 l2_k.1.1.1 l2_k.2.1.2
private def l2_B:HatSystem 787 where
 knot m:=(l2_b m.1:ℚ)/22684
 knot_strict _ j h:=div_lt_div_of_pos_right (cast_lt.mpr (l2_q _ _ h j.2)) (by norm_num)
 knot_lo:=by change (l2_b 0:ℚ)/22684=_;rw[l2_k.2.2.1];norm_num[N0]
 knot_hi:=by change (l2_b 788:ℚ)/22684=_;rw[l2_k.2.2.2.2];norm_num[N0]
private abbrev l2_n:=l2_B.linComb
private abbrev l2_R:=l2_B.linCombD
private lemma l2_aP {n}(hn:n∈l2_6):0 < n∧n<11342∧n.Coprime 22684∧Λ n=log (l2_O n).1∧Λ (22684-n)=log (l2_O n).2:=by
 have pOk {m} (hm:m<22801) (h:l2_ad m=true):m.Prime:=by
  simp only[l2_ad,and_eq_true,l2_C,all_eq_true] at h;by_contra e;have p:=Nat.minFac_prime (by omega:m≠1);have:=Nat.minFac_sq_le_self (by omega) e
  have s:m.minFac∈l2_aE:=by have c:=all_eq_true.mp l2_aj.2.1 m.minFac (List.mem_range.mpr (by nlinarith));simp only[l2_aX,or_eq_true,l2_C,any_eq_true] at c;rcases c with (a | a | a) | ⟨d,hd,_,md⟩;{nlinarith};{have:=p.two_le;omega};{exact a};{have:2<=d:=by{simp at hd;omega};rcases p.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero md) with rfl | rfl<;>omega}
  rcases h.2 _ s with a | a;{nlinarith};{exact a (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd m))}
 have c:=all_eq_true.mp l2_aj.2.2 n hn;simp only[l2_aZ,and_eq_true,l2_C] at c;obtain⟨⟨⟨a,b,g,p1,p2,e1,e2⟩,P1⟩,P2⟩:=c
 have V {q e m} (hp:q^e=m) (he:0 < e) (hq:q<22801) (hP:l2_ad q=true):Λ m=log q:=by{rw[<- hp,vonMangoldt_apply_pow (by omega),vonMangoldt_apply_prime (pOk hq hP)]}
 exact⟨a,b,g,V p1 e1 (by unfold l2_O;split_ifs<;>omega) P1,V p2 e2 (by unfold l2_O;split_ifs<;>omega) P2⟩
private lemma l2_aA (a b:ℕ)(hb:0 < b):0<=(a:ℝ)/b-(a/b:ℕ)∧(a:ℝ)/b-(a/b:ℕ)<1:=by
 have p:(0:ℝ) < b:=cast_pos.mpr hb;have c:((a/b:ℕ):ℝ)*b<=a:=by{exact_mod_cast Nat.div_mul_le_self a b};have d:(a:ℝ) < ((a/b:ℕ):ℝ)*b+b:=by{exact_mod_cast Nat.lt_div_mul_add hb (a:=a)};exact⟨by rw[sub_nonneg,le_div_iff₀ p];exact c,by rw[sub_lt_iff_lt_add,div_lt_iff₀ p];linarith⟩
private lemma l2_aC {p q:ℕ}(hq:1<=q)(hqp:q<=p)(h2:p<=2*q):0<=log ((p:ℝ)/q)-(l2_y p q:ℝ)/l2_m∧log ((p:ℝ)/q)-(l2_y p q:ℝ)/l2_m<=2/10^13:=by
 have sn (f:ℕ->ℕ) n:(l2_3 f n:ℝ)=∑j∈range n,(f j:ℝ):=by induction n with | zero=>simp[l2_3] | succ n ih=>simp[l2_3,l2_v,ih]
 set u:=p-q;set v:=p+q;set y:ℝ:=(u:ℝ)/v;have w:0 < v:=by{omega};have a:0<=y:=by{positivity};have b:y<=1/3:=by{rw[div_le_div_iff₀ (cast_pos.mpr w) (by norm_num)];exact_mod_cast (by omega:u*3<=1*v)}
 have e:(1+y)/(1-y)=(p:ℝ)/q:=by have:(u:ℝ)=p-q:=cast_sub hqp;have:(v:ℝ)=p+q:=cast_add p q;have:(q:ℝ)≠0:=by{positivity};have:(v:ℝ)≠0:=by{positivity};have:1-y≠0:=by{linarith};grind
 let t (j:ℕ):ℝ:=y^(2*j+1)/(2*j+1:ℝ);set M:=∑j∈range 14,t j
 have s1:=e▸sum_range_le_log_div a (by linarith) 14;have s2:=e▸log_div_le_sum_range_add a (by linarith) 14
 have s3:2*(y^29/(1-y^2))<=1/10^13:=le_trans (mul_le_mul_of_nonneg_left (div_le_div₀ (by positivity) (pow_le_pow_left₀ a b 29) (by norm_num:(0:ℝ)<8/9) (by nlinarith)) (by norm_num)) (by norm_num)
 have S:(0:ℝ) < l2_m∧(10:ℝ)^18<=l2_m:=by{norm_num[l2_m]};let N j:=2*l2_m*u^(2*j+1);let D j:=(2*j+1)*v^(2*j+1)
 have ht j:0<=(2*l2_m:ℝ)*t j-((N j/D j:ℕ):ℝ)∧(2*l2_m:ℝ)*t j-((N j/D j:ℕ):ℝ)<=1:=by have d:=l2_aA (N j) (D j) (Nat.mul_pos (by omega) (pow_pos w _));have:(v:ℝ)≠0:=by{positivity};rw[show(N j:ℝ)/(D j:ℝ)=(2*l2_m:ℝ)*t j by simp only[N,D,t,y,div_pow];push_cast;field_simp] at d;exact⟨d.1,d.2.le⟩
 have hm:0<=(2*l2_m:ℝ)*M-l2_y p q∧(2*l2_m:ℝ)*M-l2_y p q<=14:=by{rw[l2_y,sn,mul_sum,<- l2_ak];exact⟨sum_nonneg fun j _=>(ht j).1,le_trans (sum_le_sum fun j _=>(ht j).2) (by norm_num)⟩};have:=l2_Q (l2_y p q:ℝ) S.1.ne';exact⟨by nlinarith[s1,hm.1],by nlinarith[s2,s3,hm.2]⟩
private lemma l2_aK {n:ℕ}(h1:1<=n)(h2:n<=22684):0<=log (n:ℝ)-(l2_K n:ℝ)/l2_a∧log (n:ℝ)-(l2_K n:ℝ)/l2_a<=1/10^10:=by
 have hl f m (a:1<=m) (b:m<2^(f+1)):2^(l2_Z f m)<=m∧m<2*2^(l2_Z f m)∧l2_Z f m<=f:=by induction f generalizing m with | zero=>simp[l2_Z];omega | succ f ih=>simp only[l2_Z];split_ifs with h;{simp;omega};{have:=ih (m/2) (by omega) (by rw[pow_succ] at b;omega);rw[pow_succ'];omega}
 have⟨p1,p2,pk⟩:=hl 15 n h1 (by omega);set k:=l2_Z 15 n;have e2:0<=log 2-(l2_aw:ℝ)/l2_m∧log 2-(l2_aw:ℝ)/l2_m<=2/10^13:=by{simpa [l2_aw] using l2_aC (p:=2) (q:=1) (by omega) (by omega) (by omega)};have st:=l2_aC Nat.one_le_two_pow p1 p2.le
 have lg:log (n:ℝ)=(k:ℝ)*log 2+log ((n:ℝ)/(2^k:ℕ)):=by{rw[log_div (by exact_mod_cast (by omega:n≠0)) (by exact_mod_cast (Nat.ne_of_gt (Nat.one_le_two_pow (n:=k)))),Nat.cast_pow,Nat.cast_ofNat,log_pow];ring};have:(k:ℝ)<=15:=by{exact_mod_cast pk};have:(0:ℝ)<=k:=Nat.cast_nonneg k;simp only[l2_K,l2_a,l2_g,Int.cast_natCast,cast_add,Nat.cast_mul,add_div,mul_div_assoc];rw[lg];exact⟨by nlinarith[e2.1,st.1],by nlinarith[e2.2,st.2]⟩
private lemma l2_aQ (a b p q r s:ℝ):∫ u in a..b,(p*u+q)*(r*u+s)=p*r*(b^3-a^3)/3+(p*s+q*r)*(b^2-a^2)/2+q*s*(b-a):=by have I {f:ℝ->ℝ} (h:Continuous f):l2_9 f volume a b:=h.intervalIntegrable a b;simp_rw[show ∀ u:ℝ,(p*u+q)*(r*u+s)=p*r*u^2+(p*s+q*r)*u^1+q*s by intro;ring];rw[integral_add (I (by fun_prop)) (I (by fun_prop)),integral_add (I (by fun_prop)) (I (by fun_prop)),integral_const_mul,integral_const_mul,integral_pow,integral_pow,integral_const];simp;ring
private def l2_c (m:ℕ):ℝ:=(l2_b m:ℝ)/22684
private lemma l2_V (m:Fin 789):(l2_B.knot m:ℝ)=l2_c m.1:=by unfold l2_B l2_c;push_cast;rfl
private lemma l2_o (p q:ℕ)(a:p < q:=by omega)(b:q<789:=by omega):l2_c p < l2_c q:=div_lt_div_of_pos_right (cast_lt.mpr (l2_q p q a b)) (by norm_num)
private lemma l2_F (p q:ℕ)(a:p<=q:=by omega)(b:q<789:=by omega):l2_c p<=l2_c q:=by rcases eq_or_lt_of_le a with rfl | l;{exact le_rfl};{exact(l2_o p q l b).le}
private def l2_e (x:l2_E)(m:ℕ):ℝ:=if h:1<=m∧m<=787 then x ⟨m-1,by omega⟩ else 0
private lemma l2_aD (x:l2_E)(k:Fin 787):l2_n x (l2_c (k.1+1))=x k:=by unfold l2_n linComb;rw[sum_eq_single k];{unfold hat hatFn;simp_rw[l2_V];have:=l2_o k.1 (k.1+1);simp[this,div_self (by linarith:l2_c (k.1+1)-l2_c k.1≠0)]};{intro i _ e;unfold hat hatFn;simp_rw[l2_V];have:=l2_o i.1 (i.1+1);have:=l2_o (i.1+1) (i.1+2);rcases lt_or_gt_of_ne (Fin.val_ne_of_ne e) with h | h;{have:=l2_F (i.1+2) (k.1+1);split_ifs<;>linarith};{have:=l2_F (k.1+1) i.1;split_ifs<;>linarith}};{exact fun h=>absurd (mem_univ k) h}
private lemma l2_1 (x:l2_E){u:ℝ}(hu:u<=l2_c 0∨l2_c 788<=u):l2_n x u=0∧l2_R x u=0:=by have z (i:Fin 787):l2_B.hat i u=0∧l2_B.hatD i u=0:=by{unfold hat hatD hatFn hatDeriv;simp_rw[l2_V];have:=l2_F 0 i.1;have:=l2_o i.1 (i.1+1);have:=l2_o (i.1+1) (i.1+2);have:=l2_F (i.1+2) 788;rcases hu with h | h<;>constructor<;>split_ifs<;>linarith};exact⟨l2_N fun i _=>by rw[(z i).1,mul_zero],l2_N fun i _=>by rw[(z i).2,mul_zero]⟩
private lemma l2_ah (x:l2_E){m}(hm:m<788){u:ℝ}(hu:u∈Ioo (l2_c m) (l2_c (m+1))):let a:=l2_c m;let b:=l2_c (m+1);l2_n x u=(l2_e x m*(b-u)+l2_e x (m+1)*(u-a))/(b-a)∧l2_n x u/2-u*l2_R x u=(l2_e x m*(b+u)-l2_e x (m+1)*(a+u))/(2*(b-a)):=by
 dsimp;set a:=l2_c m;set b:=l2_c (m+1);have:l2_c m < u:=hu.1;have:u < l2_c (m+1):=hu.2;have:b-a≠0:=by{linarith}
 have H (i:Fin 787):l2_B.hat i u=(if i.1=m then(u-a)/(b-a) else if i.1+1=m then(b-u)/(b-a) else 0)∧l2_B.hatD i u=(if i.1=m then 1/(b-a) else if i.1+1=m then -1/(b-a) else 0):=by unfold hat hatD hatFn hatDeriv;simp_rw[l2_V];have:=l2_o i.1 (i.1+1);have:=l2_o (i.1+1) (i.1+2);have:i.1+2<=m->l2_c (i.1+2)<=l2_c m:=fun _=>l2_F (i.1+2) m;have:m+1<=i.1->l2_c (m+1)<=l2_c i.1:=fun _=>l2_F (m+1) i.1;simp only[a,b];grind
 have h1 k (v:ℝ) (hk:k<=788):(∑i,if i.1+1=k then x i*v else 0)=l2_e x k*v:=by unfold l2_e;split_ifs with h;{rw[sum_eq_single ⟨k-1,by omega⟩];{simp[Nat.sub_add_cancel h.1]};{intro i _ e;simp[show i.1+1≠k from fun q=>e (Fin.ext (by dsimp;omega))]};{exact fun h=>absurd (mem_univ _) h}};{rw[zero_mul];exact l2_N fun i _=>by simp[show i.1+1≠k by omega]}
 have S p q (g:l2_E) (hg:∀ i,g i=if i.1=m then x i*q else if i.1+1=m then x i*p else 0):∑i,g i=l2_e x m*p+l2_e x (m+1)*q:=by rw[<- h1 m p (by omega),<- h1 (m+1) q (by omega),<- l2_8];exact l2_j fun i _=>by rw[hg i];by_cases c:i.1=m;{simp[c]};{by_cases d:i.1+1=m<;>simp[c,d]}
 have f:=S ((b-u)/(b-a)) ((u-a)/(b-a)) (fun i=>x i*l2_B.hat i u) fun i=>by rw[(H i).1];split_ifs<;>simp
 have d:=S (-1/(b-a)) (1/(b-a)) (fun i=>x i*l2_B.hatD i u) fun i=>by rw[(H i).2];split_ifs<;>simp
 change l2_n x u=_ at f;change l2_R x u=_ at d;exact⟨by rw[f];ring,by rw[f,d];field_simp;ring⟩
private lemma l2_aa {a b:ℝ}(hab:a<=b){g h:ℝ->ℝ}(hc:ContinuousOn h (Icc a b))(he:∀ u∈Ioo a b,g u=h u):l2_9 g volume a b∧∫ u in a..b,g u=∫ u in a..b,h u:=by have I (f:ℝ->ℝ):l2_9 f volume a b↔IntegrableOn f (Ioc a b) volume:=intervalIntegrable_iff_integrableOn_Ioc_of_le hab;have e:∀ᵐ u ∂volume,u∈Ioc a b->g u=h u:=by{rw[ae_iff];exact measure_mono_null (fun u hu=>by simp only[Set.mem_ofPred_eq,not_imp] at hu;by_contra n;exact hu.2 (he u ⟨hu.1.1,lt_of_le_of_ne hu.1.2 n⟩)) Real.volume_singleton};have hi:=(I h).mp (hc.intervalIntegrable_of_Icc hab);refine⟨(I g).mpr (hi.congr (Filter.EventuallyEq.symm ((ae_restrict_iff' measurableSet_Ioc).mpr e))),?_⟩;rw[integral_of_le hab,integral_of_le hab];exact setIntegral_congr_ae measurableSet_Ioc e
private lemma l2_ao {g:ℝ->ℝ}(hL:∀ u∈Ioo (0:ℝ) (l2_c 0),g u=0)(hR:∀ u∈Ioo (l2_c 788) 1,g u=0)(hi:∀ m<788,l2_9 g volume (l2_c m) (l2_c (m+1))):∫ u in Ioo (0:ℝ) 1,g u=∑m∈range 788,∫ u in (l2_c m)..(l2_c (m+1)),g u:=by have iL:=l2_aa (g:=g) (by unfold l2_c;rw[l2_k.2.2.1];norm_num) continuousOn_const hL;have iR:=l2_aa (g:=g) (by unfold l2_c;rw[l2_k.2.2.2.2];norm_num) continuousOn_const hR;have iM n (hn:n<=788):l2_9 g volume (l2_c 0) (l2_c n):=by{induction n with | zero=>exact IntervalIntegrable.refl | succ n ih=>exact(ih (by omega)).trans (hi n (by omega))};rw[<- integral_Ioc_eq_integral_Ioo,<- integral_of_le (by norm_num:(0:ℝ)<=1),<- integral_add_adjacent_intervals (iL.1.trans (iM 788 le_rfl)) iR.1,<- integral_add_adjacent_intervals iL.1 (iM 788 le_rfl),iL.2,iR.2,integral_zero,integral_zero,zero_add,add_zero,<- sum_integral_adjacent_intervals hi]
private abbrev l2_ab (A B:ℕ):ℝ:=(l2_aF A B:ℝ)/((l2_Y*(B-A):ℕ):ℝ)
private abbrev l2_ac (A B:ℕ):ℝ:=(l2_aG A B:ℝ)/((l2_Y*(B-A):ℕ):ℝ)
private abbrev l2_W (A B:ℕ):ℝ:=(l2_aH A B:ℝ)/((l2_as*(B-A):ℕ):ℝ)
private abbrev l2_u (s:ℕ):ℝ:=(s:ℝ)/(68052:ℕ)
private abbrev l2_X (s:ℕ):ℝ:=(s:ℝ)/(136104:ℕ)
private def l2_z (x:l2_E)(m:ℕ):ℝ:=let s:=l2_b (m+1)-l2_b m;l2_u s*(l2_e x m*l2_e x (788-m)+l2_e x (m+1)*l2_e x (787-m))+l2_X s*(l2_e x m*l2_e x (787-m)+l2_e x (m+1)*l2_e x (788-m))
private def l2_A (x:l2_E)(m:ℕ):ℝ:=let A:=l2_b m;let B:=l2_b (m+1);l2_ac A B*l2_e x m^2+l2_ab A B*l2_e x (m+1)^2-2*l2_W A B*l2_e x m*l2_e x (m+1)
private lemma l2_a1 (x:l2_E):∫ u in Ioo (0:ℝ) 1,l2_n x u*l2_n x (1-u)=∑m∈range 788,l2_z x m:=by
 let r:l2_E:=fun i=>x ⟨786-i.1,by omega⟩
 have M (u:ℝ):l2_n x (1-u)=l2_n r u:=by unfold l2_n linComb;let f (i:Fin 787):Fin 787:=⟨786-i.1,by omega⟩;have fi:Function.Involutive f:=fun i=>Fin.ext (by dsimp[f];omega);let e:Fin 787≃Fin 787:=⟨f,f,fi,fi⟩;rw[<- Equiv.sum_comp e];refine l2_j fun i _=>congrArg _ ?_;unfold hat hatFn;simp_rw[l2_V];have s m (hm:m<=788):l2_c (788-m)=1-l2_c m:=by{unfold l2_c;have:(l2_b m:ℝ)+l2_b (788-m)=22684:=by{exact_mod_cast l2_T m};linarith};have ei:(e i).1=786-i.1:=rfl;rw[show(e i).1+2=788-i.1 by omega,show(e i).1+1=788-(i.1+1) by omega,show(e i).1=788-(i.1+2) by omega,s (i.1+2) (by omega),s (i.1+1) (by omega),s i.1 (by omega)];have:=l2_o i.1 (i.1+1);have:=l2_o (i.1+1) (i.1+2);split_ifs<;>grind
 have V m (hm:m<=788):l2_e r m=l2_e x (788-m):=by unfold l2_e;dsimp[r];grind
 have H m (hm:m<788):l2_9 (fun u=>l2_n x u*l2_n x (1-u)) volume (l2_c m) (l2_c (m+1))∧∫ u in (l2_c m)..(l2_c (m+1)),l2_n x u*l2_n x (1-u)=l2_z x m:=by
  set a:=l2_c m;set b:=l2_c (m+1);set p:=l2_e x m;set q:=l2_e x (m+1);set s:=l2_e x (788-m);set t:=l2_e x (787-m);have l:=l2_q m (m+1);have o:=l2_o m (m+1);have:b-a≠0:=by{linarith}
  have I:=l2_aa (g:=fun u=>l2_n x u*l2_n x (1-u)) (h:=fun u=>((q-p)/(b-a)*u+(p*b-q*a)/(b-a))*((t-s)/(b-a)*u+(s*b-t*a)/(b-a))) o.le (by fun_prop:Continuous _).continuousOn fun u hu=>by rw[M,(l2_ah x hm hu).1,(l2_ah r hm hu).1,V m (by omega),V (m+1) (by omega),show 788-(m+1)=787-m by omega];simp only[a,b,p,q,s,t];field_simp;ring
  refine⟨I.1,?_⟩;rw[I.2,l2_aQ];have e:b-a=((l2_b (m+1)-l2_b m:ℕ):ℝ)/22684:=by{simp only[a,b,l2_c];rw[cast_sub l.le];ring};have w:(b-a)/3*(p*s+q*t)+(b-a)/6*(p*t+q*s)=l2_z x m:=by{unfold l2_z l2_u l2_X;dsimp[p,q,s,t];rw[e];ring};rw[<- w];field_simp;ring
 rw[l2_ao (fun u hu=>by rw[(l2_1 x (Or.inl hu.2.le)).1,zero_mul]) (fun u hu=>by rw[(l2_1 x (Or.inr hu.1.le)).1,zero_mul]) fun m hm=>(H m hm).1];exact l2_j fun m hm=>(H m (l2_s hm)).2
private lemma l2_a0 (hnw:∀ {u:ℝ},0 < u->u<=1->∀ {q:ℚ},u<=(q:ℝ)->q<=1->normWeight u<=(stepCapQ q:ℝ))(x:l2_E):normForm (l2_n x) (l2_R x) (l2_n x) (l2_R x)/27000<=∑m∈range 788,l2_A x m:=by
 have cE {B:ℕ} (hB:B<=22684):(l2_U B:ℚ)/1000=stepCapQ ((B:ℚ)/22684):=by have h (k:ℕ) (q:ℚ) (a:(k:ℚ)/22684<=q:=by norm_num) (b:q < (k+1:ℚ)/22684:=by norm_num):(B:ℚ)/22684<=q↔B<=k:=⟨fun l=>by by_contra g;have:(k+1:ℚ)<=B:=by{exact_mod_cast (by omega:k+1<=B)};linarith,fun l=>by have:(B:ℚ)<=k:=by{exact_mod_cast l};linarith⟩;have c:(B:ℚ)/22684<=1:=by{rw[div_le_one (by norm_num)];exact_mod_cast hB};unfold l2_U stepCapQ stepBps;simp only[List.find?_cons,h 45 (1/500),h 113 (1/200),h 226 (1/100),h 453 (1/50),h 907 (1/25),h 1890 (1/12),h 3780 (1/6),h 7561 (1/3),h 11342 (1/2),h 17013 (3/4),c,decide_true];split_ifs<;>simp[*]<;>norm_num
 set f:=l2_n x;set df:=l2_R x;let g u:=normWeight u*(f u/2-u*df u)^2;rw[show normForm f df f df=∫ u in Ioo (0:ℝ) 1,g u from setIntegral_congr_fun measurableSet_Ioo fun u _=>by simp only[g];ring]
 have W {a b:ℝ} (ha:0 < a):ContinuousOn normWeight (Icc a b):=by unfold normWeight;have p:∀ u∈Icc a b,0 < (N0:ℝ)*u:=fun u hu=>mul_pos (by norm_num[N0]) (lt_of_lt_of_le ha hu.1);have c:ContinuousOn (fun u=>(N0:ℝ)*u) (Icc a b):=by{fun_prop};exact(c.rpow_const fun u hu=>Or.inl (p u hu).ne').div ((continuousOn_const.add (c.rpow_const fun u hu=>Or.inl (p u hu).ne')).const_mul _) fun u hu=>(mul_pos (mul_pos (by norm_num) pi_pos) (add_pos_of_pos_of_nonneg zero_lt_one (rpow_nonneg (p u hu).le _))).ne'
 have H m (hm:m<788):l2_9 g volume (l2_c m) (l2_c (m+1))∧(∫ u in (l2_c m)..(l2_c (m+1)),g u)/27000<=l2_A x m:=by
  set A:=l2_b m;set B:=l2_b (m+1);set a:=l2_c m;set b:=l2_c (m+1);set p:=l2_e x m;set q:=l2_e x (m+1);have l:=l2_q m (m+1);have o:=l2_o m (m+1);have:b-a≠0:=by{linarith};have a0:0 < a:=lt_of_lt_of_le (by unfold l2_c;rw[l2_k.2.2.1];norm_num) (l2_F 0 m);have hB:B<=22684:=by{have:=l2_T (m+1);omega};let L u:=(p-q)/(2*(b-a))*u+(p*b-q*a)/(2*(b-a));let Q u:=L u*L u;have C:ContinuousOn Q (Icc a b):=(by fun_prop:Continuous Q).continuousOn
  have I:=l2_aa (g:=g) (h:=fun u=>normWeight u*Q u) o.le ((W a0).mul C) fun u hu=>by simp only[g,Q,L,f,df,(l2_ah x hm hu).2,a,b,p,q];field_simp;ring
  refine⟨I.1,?_⟩;rw[I.2]
  have M:∫ u in a..b,normWeight u*Q u<=((l2_U B:ℝ)/1000)*∫ u in a..b,Q u:=by rw[<- integral_const_mul];refine integral_mono_on o.le (((W a0).mul C).intervalIntegrable_of_Icc o.le) ((continuousOn_const.mul C).intervalIntegrable_of_Icc o.le) fun u hu=>?_;have c:=congrArg ((↑):ℚ->ℝ) (cE hB);push_cast at c;have d:(B:ℚ)/22684<=1:=by{rw[div_le_one (by norm_num)];exact_mod_cast hB};have w:u<=(((B:ℚ)/22684:ℚ):ℝ):=by{push_cast;exact hu.2};rw[c];exact l2_aI (hnw (lt_of_lt_of_le a0 hu.1) (le_trans w (by exact_mod_cast d)) w d) (mul_self_nonneg _)
  have E:((l2_U B:ℝ)/1000)*(∫ u in a..b,Q u)/27000=l2_A x m:=by{simp only[Q,L];rw[l2_aQ];have:(B:ℝ)-A≠0:=sub_ne_zero.mpr (cast_lt.mpr l).ne';dsimp[l2_A,l2_ac,l2_ab,l2_W,l2_aG,l2_aF,l2_aH,l2_Y,l2_as,a,b,l2_c,A,B,p,q] at this ⊢;push_cast;rw[cast_sub l.le];field_simp;ring};linarith[div_le_div_of_nonneg_right M (by norm_num:(0:ℝ)<=27000)]
 rw[l2_ao (fun u hu=>by have:=l2_1 x (Or.inl hu.2.le);simp[g,f,df,this.1,this.2]) (fun u hu=>by have:=l2_1 x (Or.inr hu.1.le);simp[g,f,df,this.1,this.2]) (fun m hm=>(H m hm).1),sum_div];exact sum_le_sum fun m hm=>(H m (l2_s hm)).2
private def l2_S (s:ℝ)(p1 p2:ℕ):ℝ:=if p1=0 then 0 else log p1*log p2/(s*22684)
private lemma l2_aU (s:ℝ)(x:l2_E):((∑n∈(Finset.Ioo 0 N0).filter (·.Coprime N0),Λ n*Λ (N0-n)*l2_n x (n/N0)*l2_n x ((N0-n:ℕ)/N0))/N0)/s=2*∑k∈range 393,l2_S s (l2_i k).2.1 (l2_i k).2.2*l2_e x (k+1)*l2_e x (787-k):=by
 let G n:=Λ n*Λ (22684-n)*l2_n x (n/22684)*l2_n x ((22684-n:ℕ)/22684);let F:=(Finset.Ioo 0 22684).filter (·.Coprime 22684);let L:=(Finset.Ioo 0 11342).filter (·.Coprime 22684)
 rw[show(Finset.Ioo 0 N0).filter (·.Coprime N0)=F by ext;simp only[F,mem_filter];rfl];simp only[N0,Nat.cast_ofNat]
 have N {m} (h:l2_ap m=true):¬ IsPrimePow m:=by have s p k a b:(l2_2 p k a b).1*(l2_2 p k a b).2=a*b:=by{induction k generalizing a b with | zero=>rfl | succ k ih=>simp only[l2_2];split_ifs with u;{rw[ih,mul_assoc,Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero u)]};{rfl}};unfold l2_ap at h;split_ifs at h with u;{interval_cases m<;>simp[not_isPrimePow_zero,not_isPrimePow_one]};{rcases any_eq_true.mp h with⟨p,_,hp⟩;split_ifs at hp with d;obtain⟨a,b,c⟩:=l2_C.mp hp;set z:=l2_2 p 16 1 m;have w:z.1*z.2=m:=by{simpa [z] using s p 16 1 m};intro e;rw[isPrimePow_nat_iff] at e;rcases e with⟨q,k,hq,_,r⟩;rcases (Nat.dvd_prime_pow hq).mp ⟨z.2,by rw[r,w]⟩ with⟨i,_,hi⟩;rcases (Nat.dvd_prime_pow hq).mp ⟨z.1,by rw[r,<- w,mul_comm]⟩ with⟨j,_,hj⟩;exact hq.not_dvd_one (c▸Nat.dvd_gcd (hi▸dvd_pow_self q (by rintro rfl;simp at hi;omega)) (hj▸dvd_pow_self q (by rintro rfl;simp at hj;omega)))}
 have cp {n} (hn:n<22684) (h:n.Coprime 22684):(22684-n).Coprime 22684:=by rw[Nat.coprime_comm] at h ⊢;exact(Nat.coprime_self_sub_right (by omega)).mpr h
 have hf:∑n∈F,G n=2*∑n∈L,G n:=by rw[<- sum_filter_add_sum_filter_not F (·<11342),show F.filter (·<11342)=L by ext n;simp[F,L];omega,show ∑n∈F.filter (fun n=>¬ n<11342),G n=∑n∈L,G n from sum_bij (fun n _=>22684-n) (fun n h=>by simp[F,L] at h ⊢;have:n≠11342:=by{rintro rfl;exact absurd h.1.2 (by decide)};exact⟨⟨by omega,by omega⟩,cp h.1.1.2 h.1.2⟩) (fun a ha b hb _=>by simp[F] at ha hb;omega) (fun m h=>by simp[L,F] at h ⊢;exact⟨22684-m,⟨⟨⟨by omega,by omega⟩,cp (by omega) h.2⟩,by omega⟩,by omega⟩) (fun n h=>by simp[F] at h;simp only[G,show 22684-(22684-n)=n by omega];ring)];ring
 rw[hf,mul_div_assoc,mul_div_assoc];apply congrArg (2*·);rw[sum_div,sum_div];let S:=(range 393).filter (fun k=>(l2_i k).2.1≠0)
 have M k (hk:k<393):l2_i k∈l2_L:=by rw[l2_i,l2_M _ _ (by rw[l2_k.1.1.1];exact hk)];exact getElem_mem _
 have P {k} (h:k∈S):(l2_i k).1∈l2_6:=by simp only[S,mem_filter,mem_range] at h;rw[<- l2_aj.1.1,List.mem_map];exact⟨l2_i k,List.mem_filter.mpr ⟨M k h.1,decide_eq_true h.2⟩,rfl⟩
 have I:InjOn (fun k=>(l2_i k).1) S:=fun a ha b hb h=>by simp only[S,mem_coe,mem_filter,mem_range] at ha hb;dsimp at h;rw[<- l2_al a ha.1,<- l2_al b hb.1] at h;by_contra e;rcases lt_or_gt_of_ne e with l | l;{exact absurd h (l2_q (a+1) (b+1)).ne};{exact absurd h (l2_q (b+1) (a+1)).ne'}
 have U:S.image (fun k=>(l2_i k).1)⊆L:=fun n h=>by rcases mem_image.mp h with⟨k,hk,rfl⟩;have v:=l2_aP (P hk);exact mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨v.1,v.2.1⟩,v.2.2.1⟩
 have H:∑n∈L,G n/22684/s=∑k∈S,G (l2_i k).1/22684/s:=by rw[<- sum_image (f:=fun n=>G n/22684/s) I];symm;apply sum_subset U;intro n h u;simp[L] at h;have g:n∉l2_6:=fun g=>u<|by{rw[<- l2_aj.1.1,List.mem_map] at g;rcases g with⟨t,w,rfl⟩;rcases List.mem_filter.mp w with⟨m,e⟩;rcases List.getElem_of_mem m with⟨k,j,rfl⟩;exact mem_image.mpr ⟨k,mem_filter.mpr ⟨mem_range.mpr (l2_k.1.1.1▸j),by rw[l2_i,l2_M _ _ j];exact l2_C.mp e⟩,congrArg Prod.fst (l2_M _ _ j)⟩};have ab d a (h0:l2_aq l2_ar d a=true) (p:a<=n) (q:n < a+2^d):l2_ar n=true:=by{induction d generalizing a with | zero=>exact(show n=a by omega)▸h0 | succ d ih=>rw[l2_aq,and_eq_true] at h0;rw[pow_succ'] at q;exact if w:n < a+2^d then ih a h0.1 p w else ih _ h0.2 (by omega) (by omega)};have c:=ab 14 0 l2_a4 (by omega) (by omega);simp only[l2_ar,or_eq_true,l2_C] at c;rcases c with ((a | a) | a) | a;{rcases a with a | a | a<;>omega};{simp[G,vonMangoldt_eq_zero_iff.mpr (N a)]};{simp[G,vonMangoldt_eq_zero_iff.mpr (N a)]};{exact absurd a g}
 rw[H];symm;rw[<- sum_subset (filter_subset (fun k=>(l2_i k).2.1≠0) (range 393)) fun k hk h=>by simp only[mem_filter,mem_range] at h;simp[l2_S,show(l2_i k).2.1=0 by grind[l2_s hk]]];symm;refine l2_j fun k hk=>?_
 have r:=mem_filter.mp hk;have q:=l2_s r.1;have v:=l2_aP (P hk);have B:=(or_eq_true_iff.mp (all_eq_true.mp l2_aj.1.2 (l2_i k) (M k q)) |>.imp l2_C.mp l2_C.mp).resolve_left r.2
 have a:((l2_i k).1:ℝ)/22684=l2_c (k+1):=by{unfold l2_c;rw[l2_al k]};have b:((22684-(l2_i k).1:ℕ):ℝ)/22684=l2_c ((786-k)+1):=by{unfold l2_c;have:=l2_T (k+1);rw[show 788-(k+1)=(786-k)+1 by omega,l2_al k] at this;rw[show 22684-(l2_i k).1=l2_b ((786-k)+1) by omega]}
 have V j (h1:1<=j) (h2:j<=787) (i:Fin 787) (hi:i.1+1=j):l2_e x j=x i:=by{unfold l2_e;split_ifs;{exact congrArg x (Fin.ext (by dsimp;omega))};omega};have c:=V (k+1) (by omega) (by omega) ⟨k,by omega⟩ rfl;have d:=V (787-k) (by omega) (by omega) ⟨786-k,by omega⟩ (by dsimp;omega)
 simp only[G,l2_S,r.2,ite_false,v.2.2.2.1,v.2.2.2.2,<- congrArg Prod.fst B,<- congrArg Prod.snd B,a,b,c,d];rw[l2_aD x ⟨k,by omega⟩,l2_aD x ⟨786-k,by omega⟩];ring
private def l2_am (p:ℕ):ℕ:=if p=393 then 786 else if p<393 then 2*p else 2*(786-p)+1
private def l2_p (s:ℝ)(i:ℕ):ℝ×ℝ×ℝ×ℝ:=if i=786 then let x:=l2_b 393;(l2_u (22684-2*x)-(l2_ab x 11342+l2_ac 11342 (22684-x)),l2_X (11342-x)+l2_W 11342 (22684-x),l2_X (11342-x)+l2_W x 11342,0) else let k:=i/2;let a:=l2_b k;let b:=l2_b (k+1);let c:=l2_b (k+2);if i % 2=0 then(-(l2_ab a b+l2_ac b c),if 0 < k then l2_X (b-a) else 0,if 0 < k then l2_W a b else 0,0) else let t:=l2_i k;(-(l2_ab (22684-c) (22684-b)+l2_ac (22684-b) (22684-a)),l2_u (c-a)-l2_S s t.2.1 t.2.2,if 0 < k then l2_W (22684-b) (22684-a) else 0,if 0 < k then l2_X (b-a) else 0)
private def l2_an (r:ℝ×ℝ×ℝ×ℝ)(y:ℕ->ℝ)(i:ℕ):ℝ:=r.1*y (i+3)^2+2*r.2.1*y (i+3)*y (i+2)+2*r.2.2.1*y (i+3)*y (i+1)+2*r.2.2.2*y (i+3)*y i
private def l2_H (R:ℕ->ℝ×ℝ×ℝ×ℝ)(y:ℕ->ℝ):ℝ:=∑i∈l2_h,l2_an (R i) y i
private lemma l2_aV (s:ℝ)(y:ℕ->ℝ)(z:l2_ax y):let x:l2_E:=fun p=>y (l2_am p.1+3);(∑m∈range 788,(l2_z x m-l2_A x m))-2*∑k∈range 393,l2_S s (l2_i k).2.1 (l2_i k).2.2*l2_e x (k+1)*l2_e x (787-k)=l2_H (l2_p s) y:=by
 dsimp;let x:l2_E:=fun p=>y (l2_am p.1+3);let C m:=l2_z x m-l2_A x m;let T i:=l2_an (l2_p s i) y i
 have H:∑m∈range 788,C m=(∑k∈range 393,(C k+C (787-k)))+(C 393+C 394):=by have h:∑m∈range 394,C (394+m)=∑m∈range 394,C (787-m):=by{rw[<- sum_range_reflect];exact l2_j fun m hm=>by have:=l2_s hm;congr 1;omega};rw[show 788=394+394 from rfl,sum_range_add,h,l2_v,l2_v (fun m=>C (787-m)) 393,l2_8];norm_num;ring
 have G:l2_H (l2_p s) y=(∑k∈range 393,(T (2*k)+T (2*k+1)))+T 786:=by change ∑i∈range 787,T i=_;rw[l2_v];apply congrArg (·+T 786);have p n:∑i∈range (2*n),T i=∑k∈range n,(T (2*k)+T (2*k+1)):=by{induction n with | zero=>simp | succ n ih=>rw[Nat.mul_succ,l2_v,l2_v,ih,l2_v];ring};exact p 393
 let K k:=-l2_ac (l2_b k) (l2_b (k+1))*y (2*k+1)^2-l2_ab (22684-l2_b (k+1)) (22684-l2_b k)*y (2*k+2)^2+2*l2_u (l2_b (k+1)-l2_b k)*y (2*k+2)*y (2*k+1)
 have V k (hk:k<393):l2_e x k=y (2*k+1)∧l2_e x (k+1)=y (2*k+3)∧l2_e x (787-k)=y (2*k+4)∧l2_e x (788-k)=y (2*k+2):=by refine⟨?_,?_,?_,?_⟩<;>(simp only[l2_e,l2_am,x];grind)
 have S k (hk:k∈range 393):C k+C (787-k)-2*(l2_S s (l2_i k).2.1 (l2_i k).2.2*l2_e x (k+1)*l2_e x (787-k))=T (2*k)+T (2*k+1)-(K (k+1)-K k):=by rw[mem_range] at hk;have:=l2_q k (k+1);have:=l2_q (k+1) (k+2);have s0:=l2_T k;have s1:=l2_T (k+1);have B0:l2_b (787-k)=22684-l2_b (k+1):=by{rw[show 788-(k+1)=787-k by omega] at s1;omega};have B1:l2_b (788-k)=22684-l2_b k:=by{omega};have sp:l2_u (l2_b (k+2)-l2_b k)=l2_u (l2_b (k+1)-l2_b k)+l2_u (l2_b (k+2)-l2_b (k+1)):=by{unfold l2_u;rw[show l2_b (k+2)-l2_b k=(l2_b (k+1)-l2_b k)+(l2_b (k+2)-l2_b (k+1)) by omega,cast_add];ring};have⟨e1,e2,e3,e4⟩:=V k hk;simp only[C,T,K,l2_an,l2_z,l2_A,l2_p,show 787-k+1=788-k by omega,B0,B1,show 22684-l2_b k-(22684-l2_b (k+1))=l2_b (k+1)-l2_b k by omega,show 788-(787-k)=k+1 by omega,show 787-(787-k)=k by omega,e1,e2,e3,e4,show 2*k≠786 by omega,show 2*k+1≠786 by omega,show 2*k/2=k by omega,show(2*k+1)/2=k by omega,show(2*k) % 2=0 by omega,show(2*k+1) % 2≠0 by omega,ite_true,ite_false,Nat.mul_add,Nat.add_assoc];rw[sp];split_ifs;{ring};{have:k=0:=by{omega};subst this;simp[z.1,z.2.1,z.2.2];ring}
 have L:C 393+C 394=T 786+K 393:=by have x5:l2_b 395=22684-l2_b 393:=by{have:=l2_T 393;rw[show 788-393=395 from rfl] at this;omega};have:=l2_q 393 394;have h2:l2_u (22684-2*l2_b 393)=2*l2_u (11342-l2_b 393):=by{unfold l2_u;rw[show 22684-2*l2_b 393=2*(11342-l2_b 393) by omega,Nat.cast_mul,Nat.cast_ofNat];ring};simp only[C,T,K,l2_an,l2_z,l2_A,l2_e,l2_p,l2_am,x,l2_k.2.2.2.1,x5,show 22684-l2_b 393-11342=11342-l2_b 393 by omega];norm_num;rw[h2];ring
 have:K 0=0:=by{simp[K,z.2.1,z.2.2]};rw[H,G];have W:=l2_j S;rw[l2_ak,l2_ak,sum_range_sub K 393,<- mul_sum] at W;linarith
private abbrev l2_t (k:ℕ):ℤ:=(l2_d (k-2)).d1
private abbrev l2_P (k:ℕ):ℤ:=(l2_d (k-2)).l1
private abbrev l2_4 (k:ℕ):ℤ:=(l2_d (k-2)).l2
private abbrev l2_ay (k:ℕ):ℤ:=(l2_d (k-2)).l3
private lemma l2_aL (k:ℕ)(hk:k<790:=by omega):l2_t k≠0∧-4*l2_g<=l2_t k∧l2_t k<=4*l2_g:=by have ok {n} (hn:n<=787):(l2_d n).ok=true:=by{obtain⟨d,hd⟩:∃ d,787=n+d:=⟨787-n,by omega⟩;induction d generalizing n with | zero=>exact(show n=787 by omega)▸l2_aT.1 | succ d ih=>exact(Bool.and_eq_true_iff.mp (ih (n:=n+1) (by omega) (by omega))).1};by_cases h3:k<3;{simp only[l2_t,show k-2=0 by omega,l2_d];refine⟨by norm_num,?_,?_⟩<;>norm_num[l2_g,l2_m]};{have h:=ok (by omega:k-2<=787);unfold l2_t;rw[show k-2=(k-3)+1 by omega] at h ⊢;simp only[l2_d,l2_w,and_eq_true,l2_C] at h ⊢;exact h.2}
private def l2_f (i k:ℕ):ℝ:=if i=k then 1 else if i=k+1 then(l2_P i:ℝ)/l2_a else if i=k+2 then(l2_4 i:ℝ)/l2_a else if i=k+3 then(l2_ay i:ℝ)/l2_a else 0
private def l2_J (k:ℕ):ℝ:=(l2_t k:ℝ)/l2_a
private def l2_r (i j:ℕ):ℝ:=∑k∈range 790,l2_f i k*l2_J k*l2_f j k
private lemma l2_aM (a b:ℤ)(hb:b≠0):|((a/b:ℤ):ℝ)*b-a|<=|(b:ℝ)|:=by have:(b:ℝ)*((a/b:ℤ):ℝ)+((Int.emod a b:ℤ):ℝ)=a:=by{exact_mod_cast Int.mul_ediv_add_emod a b};have c:(0:ℝ)<=((Int.emod a b:ℤ):ℝ):=by{exact_mod_cast Int.emod_nonneg a hb};have d:((Int.emod a b:ℤ):ℝ) < abs (b:ℝ):=by{exact_mod_cast Int.emod_lt a hb};rw[show((a/b:ℤ):ℝ)*b-a=-((Int.emod a b:ℤ):ℝ) by linarith,abs_neg,abs_of_nonneg c];exact d.le
private lemma l2_5 (x:ℤ):-(1/l2_a)<=(x:ℝ)/l2_a^3-((x/l2_l:ℤ):ℝ)/l2_a∧(x:ℝ)/l2_a^3-((x/l2_l:ℤ):ℝ)/l2_a<=1/l2_a:=by have s:=l2_aJ.1;have e:=l2_I (l2_aM x l2_l (by norm_num[l2_l,l2_g,l2_m]));rw[show(l2_l:ℝ)=l2_a^2 by simp[l2_l];ring,abs_of_pos (sq_pos_of_pos s)] at e;have:=l2_Q (x:ℝ) (pow_ne_zero 3 s.ne');have:=l2_Q ((x/l2_l:ℤ):ℝ) s.ne';have:=l2_Q (1:ℝ) s.ne';have:=sq_pos_of_pos s;have:=pow_pos s 3;constructor<;>nlinarith
private lemma l2_aB (u d:ℤ)(hd:d≠0∧-4*l2_g<=d∧d<=4*l2_g):|(((u*l2_g)/d:ℤ):ℝ)/l2_a*((d:ℝ)/l2_a)-(u:ℝ)/l2_a|<=4/l2_a:=by have s:=l2_aJ.1;have e:=l2_aM (u*l2_g) d hd.1;have h4:|(d:ℝ)|<=4*l2_a:=by{unfold l2_a;exact abs_le.mpr ⟨by exact_mod_cast hd.2.1,by exact_mod_cast hd.2.2⟩};rw[show(((u*l2_g)/d:ℤ):ℝ)/l2_a*((d:ℝ)/l2_a)-(u:ℝ)/l2_a=((((u*l2_g)/d:ℤ):ℝ)*d-((u*l2_g:ℤ):ℝ))/l2_a^2 by push_cast;field_simp,abs_div,abs_of_pos (sq_pos_of_pos s),div_le_div_iff₀ (sq_pos_of_pos s) s];nlinarith[le_trans e h4]
private lemma l2_aN {i}(hi:i<787){f:ℕ->ℝ}(hz:∀ k<790,(i+3 < k∨k < i)->f k=0):∑k∈range 790,f k=f (i+3)+f (i+2)+f (i+1)+f i:=by rw[(sum_subset (range_mono (by omega:i+4<=790)) fun k hk l=>hz k (l2_s hk) (Or.inl (by simp at l;omega))).symm,l2_v,l2_v,l2_v,l2_v,l2_N fun k hk=>hz k (by have:=l2_s hk;omega) (Or.inr (l2_s hk))];ring
private lemma l2_aW {i}(hi:i<787):let r:=l2_G i;|l2_r (i+3) (i+3)-(r.1:ℝ)/l2_a|<=3/l2_a∧|l2_r (i+3) (i+2)-(r.2.1:ℝ)/l2_a|<=6/l2_a∧|l2_r (i+3) (i+1)-(r.2.2.1:ℝ)/l2_a|<=5/l2_a∧|l2_r (i+3) i-(r.2.2.2:ℝ)/l2_a|<=4/l2_a:=by
 dsimp;set r:=l2_G i;have sh:(l2_d i).d2=l2_t (i+1)∧(l2_d i).d3=l2_t i∧(l2_d i).m=l2_P (i+1):=by{cases i with | zero=>exact⟨rfl,rfl,rfl⟩ | succ j=>cases j<;>exact⟨rfl,rfl,rfl⟩};have⟨B,C,M⟩:=sh;have A:(l2_d i).d1=l2_t (i+2)∧(l2_d i).l1=l2_P (i+2)∧(l2_d i).l2=l2_4 (i+2):=⟨rfl,rfl,rfl⟩
 have G j:l2_r (i+3) j=l2_f (i+3) (i+3)*l2_J (i+3)*l2_f j (i+3)+l2_f (i+3) (i+2)*l2_J (i+2)*l2_f j (i+2)+l2_f (i+3) (i+1)*l2_J (i+1)*l2_f j (i+1)+l2_f (i+3) i*l2_J i*l2_f j i:=l2_aN hi fun k _ _=>by grind[l2_f]
 have L p:l2_f p p=1∧l2_f (p+1) p=(l2_P (p+1):ℝ)/l2_a∧l2_f (p+2) p=(l2_4 (p+2):ℝ)/l2_a∧l2_f (p+3) p=(l2_ay (p+3):ℝ)/l2_a:=by grind[l2_f]
 have Z (p q:ℕ) (h:p < q:=by omega):l2_f p q=0:=by{grind[l2_f]};set c:=l2_ay (i+3);set b:=l2_4 (i+3);set a:=l2_P (i+3);set p:=l2_t i;set q:=l2_t (i+1);set w:=l2_t (i+2);set u:=l2_P (i+1);set v:=l2_P (i+2);set z:=l2_4 (i+2)
 have hc:c=(r.2.2.2*l2_g)/p:=by{change (l2_w (l2_d i) r).l3=_;simp[l2_w,C,p]};have hb:b=((r.2.2.1-(c*p*u)/l2_l)*l2_g)/q:=by{change (l2_w (l2_d i) r).l2=_;simp only[l2_w,B,C,M,<- hc,p,q,u]}
 have ha:a=((r.2.1-(c*p*z)/l2_l-(b*q*v)/l2_l)*l2_g)/w:=by{change (l2_w (l2_d i) r).l1=_;simp only[l2_w,A.1,A.2.1,A.2.2,B,C,M,<- hc,<- hb,p,q,w,v,z]};have hd:l2_t (i+3)=r.1-(c*c*p)/l2_l-(b*b*q)/l2_l-(a*a*w)/l2_l:=by{change (l2_w (l2_d i) r).d1=_;simp only[l2_w,A.1,A.2.1,A.2.2,B,C,M,<- hc,<- hb,<- ha,p,q,w]};refine⟨?_,?_,?_,?_⟩
 on_goal 1=>rw[G,(L (i+3)).1,(L (i+2)).2.1,(L (i+1)).2.2.1,(L i).2.2.2];unfold l2_J;rw[hd];have:=l2_5 (c*c*p);have:=l2_5 (b*b*q);have:=l2_5 (a*a*w)
 on_goal 2=>rw[G,Z (i+2) (i+3),(L (i+2)).1,(L (i+2)).2.1,(L (i+1)).2.1,(L (i+1)).2.2.1,(L i).2.2.1,(L i).2.2.2];have e:=l2_aB (r.2.1-(c*p*z)/l2_l-(b*q*v)/l2_l) w (l2_aL (i+2));rw[<- ha,abs_le] at e;have:=l2_5 (b*q*v);have:=l2_5 (c*p*z)
 on_goal 3=>rw[G,Z (i+1) (i+3),Z (i+1) (i+2),(L (i+1)).1,(L (i+1)).2.2.1,(L i).2.1,(L i).2.2.2];have e:=l2_aB (r.2.2.1-(c*p*u)/l2_l) q (l2_aL (i+1));rw[<- hb,abs_le] at e;have:=l2_5 (c*p*u)
 on_goal 4=>rw[G,Z i (i+3),Z i (i+2),Z i (i+1),(L i).1,(L i).2.2.2];have e:=l2_aB r.2.2.2 p (l2_aL i);rw[<- hc,abs_le] at e
 all_goals rw[abs_le];dsimp[l2_J,a,b,c,p,q,w,u,v,z] at *;push_cast at *;ring_nf at *;constructor<;>linarith
set_option maxHeartbeats 800000 in
private lemma l2_a2 {s:ℝ}(hs:l2_a5 s){y:ℕ->ℝ}(z:l2_ax y):l2_H (fun i=>(l2_r (i+3) (i+3),l2_r (i+3) (i+2),l2_r (i+3) (i+1),l2_r (i+3) i)) y<=l2_H (l2_p s) y:=by
 obtain⟨hs1,hs2⟩:=hs;have⟨S0,_,iv⟩:=l2_aJ
 have dS (n d:ℕ) (hd:0 < d):|(n:ℝ)/d-(l2_7 n d:ℝ)/l2_a|<=1/l2_a:=by have h:=l2_aA (l2_m*n) d hd;rw[show((l2_m*n:ℕ):ℝ)/d=(n:ℝ)/d*l2_a by unfold l2_a l2_g;push_cast;ring] at h;unfold l2_7;rw[Int.cast_natCast];have:=l2_Q (((l2_m*n)/d:ℕ):ℝ) S0.ne';have:=l2_Q (1:ℝ) S0.ne';rw[abs_le];constructor<;>nlinarith[h.1,h.2]
 have aE {k} (hk:k<393):|l2_S s (l2_i k).2.1 (l2_i k).2.2-(l2_ai (l2_i k).2.1 (l2_i k).2.2:ℝ)/l2_a|<=15/10^7:=by
  set t:=l2_i k;by_cases p0:t.2.1=0;{simp[l2_S,l2_ai,p0];norm_num}
  have hm:t∈l2_L:=by{change l2_i k∈l2_L;rw[l2_i,l2_M _ _ (by rw[l2_k.1.1.1];exact hk)];exact getElem_mem _};have bp:=(or_eq_true_iff.mp (all_eq_true.mp l2_aj.1.2 t hm) |>.imp l2_C.mp l2_C.mp).resolve_left p0
  have h12:1<=t.2.1∧t.2.1<=22684∧1<=t.2.2∧t.2.2<=22684:=by{have h0:=l2_q 0 (k+1);have h9:=l2_q (k+1) 394;rw[l2_al k,l2_k.2.2.1] at h0;rw[l2_al k,l2_k.2.2.2.1] at h9;rw[congrArg Prod.fst bp,congrArg Prod.snd bp];unfold l2_O;dsimp[t];split_ifs<;>omega}
  have lg (m:ℕ) (a:1<=m) (b:m<=22684):0<=log (m:ℝ)∧log (m:ℝ)<=21/2:=⟨log_nonneg (by exact_mod_cast a),by have:=log_le_log (by positivity) (show(m:ℝ)<=(2:ℝ)^(15:ℕ) by exact_mod_cast (by omega:m<=2^15));rw[log_pow] at this;norm_num at this;linarith[log_two_lt_d9]⟩
  set u:=l2_K t.2.1;set v:=l2_K t.2.2;set a:=log (t.2.1:ℝ);set b:=log (t.2.2:ℝ);set A:=(u:ℝ)/l2_a;set B:=(v:ℝ)/l2_a;have⟨_,_⟩:=lg t.2.1 h12.1 h12.2.1;have⟨_,_⟩:=lg t.2.2 h12.2.2.1 h12.2.2.2;have⟨_,_⟩:=l2_aK h12.1 h12.2.1;have⟨_,_⟩:=l2_aK h12.2.2.1 h12.2.2.2;have:0<=A:=by{positivity};have:0<=B:=by{positivity};have pe:|a*b-A*B|<=3/10^9:=abs_le.mpr ⟨by nlinarith,by nlinarith⟩;have se:|1/s-736/1000|<=28/100000:=by{have:=l2_Q (1:ℝ) (by linarith:s≠0);rw[abs_le];constructor<;>nlinarith}
  have ie:|A*B*(736/1000)/22684-(l2_ai t.2.1 t.2.2:ℝ)/l2_a|<=1/l2_a:=by set N:=u*v*736;set D:=1000*22684*l2_m;have d:=l2_aA N D (by norm_num[D,l2_m]);simp only[l2_ai,p0,ite_false,Int.cast_natCast];rw[show(N:ℝ)/D=A*B*(736/1000)/22684*l2_a by simp only[N,D,A,B,l2_a,l2_g];push_cast;field_simp;ring] at d;have:=l2_Q ((N/D:ℕ):ℝ) S0.ne';have:=l2_Q (1:ℝ) S0.ne';rw[abs_le];constructor<;>nlinarith[d.1,d.2]
  have:0<=a*b∧a*b<=111:=⟨by nlinarith,by nlinarith⟩;simp only[l2_S,p0,ite_false];change |a*b/(s*22684)-(l2_ai t.2.1 t.2.2:ℝ)/l2_a|<=15/10^7;rw[show a*b/(s*22684)=(a*b/22684)*(1/s) by ring];rw[abs_le] at pe se ie ⊢;constructor<;>nlinarith[iv]
 have mg:(1:ℝ)/200000<=(l2_af:ℝ)/l2_a:=by{norm_num[l2_af,l2_a,l2_g,l2_m]}
 have hif (p:Prop) [Decidable p] (a:ℝ) (b:ℤ) (h:|a-(b:ℝ)/l2_a|<=1/l2_a):|(if p then a else 0)-((if p then b else 0:ℤ):ℝ)/l2_a|<=1/l2_a:=by split_ifs;{exact h};{rw[Int.cast_zero,zero_div,sub_zero,abs_zero];exact div_nonneg zero_le_one S0.le}
 have P A B (h:A < B):=And.intro (Nat.mul_pos (by decide:0 < l2_Y) (Nat.sub_pos_of_lt h)) (Nat.mul_pos (by decide:0 < l2_as) (Nat.sub_pos_of_lt h))
 let R A B h:=l2_I (dS (l2_aF A B) (l2_Y*(B-A)) (P A B h).1);let F A B h:=l2_I (dS (l2_aG A B) (l2_Y*(B-A)) (P A B h).1);let C A B h:=dS (l2_aH A B) (l2_as*(B-A)) (P A B h).2;let K p [Decidable p] A B h:=l2_I (hif p _ _ (C A B h));let D t:=l2_I (dS t 68052 (by decide));let O t:=dS t 136104 (by decide);let M p [Decidable p] t:=l2_I (hif p _ _ (O t))
 have rE {i} (hi:i<787):(49:ℝ)/10^7<=(l2_p s i).1-l2_r (i+3) (i+3)∧|(l2_p s i).2.1-l2_r (i+3) (i+2)|<=2/10^6∧|(l2_p s i).2.2.1-l2_r (i+3) (i+1)|<=1/10^7∧|(l2_p s i).2.2.2-l2_r (i+3) i|<=1/10^7:=by
  have eR:(1:ℝ)/200000-3*(1/l2_a)<=(l2_p s i).1-((l2_G i).1:ℝ)/l2_a∧|(l2_p s i).2.1-((l2_G i).2.1:ℝ)/l2_a|<=15/10^7+2*(1/l2_a)∧|(l2_p s i).2.2.1-((l2_G i).2.2.1:ℝ)/l2_a|<=2*(1/l2_a)∧|(l2_p s i).2.2.2-((l2_G i).2.2.2:ℝ)/l2_a|<=1/l2_a:=by
   unfold l2_p l2_G l2_at l2_au l2_ag l2_aR l2_av l2_ab l2_ac l2_W l2_u l2_X;by_cases h7:i=786
   on_goal 1=>subst h7;simp only[ite_true];have h1:=l2_q 393 394;rw[l2_k.2.2.2.1] at h1;have h2:11342<22684-l2_b 393:=by{omega};have:=R _ _ h1;have:=F _ _ h2;have:=l2_I (C _ _ h2);have:=l2_I (C _ _ h1);have:=D (22684-2*l2_b 393);have:=l2_I (O (11342-l2_b 393))
   on_goal 2=>simp only[h7,ite_false];set k:=i/2;have hk:k<393:=by{omega};have h1:=l2_q k (k+1);have h2:=l2_q (k+1) (k+2);have le:l2_b (k+2)<=11342:=by{rw[<- l2_k.2.2.2.1];rcases eq_or_lt_of_le (by omega:k+2<=394) with h | h;{exact h▸le_rfl};exact(l2_q _ _ h).le};by_cases he:i % 2=0
   on_goal 2=>simp only[he,ite_true];have:=R _ _ h1;have:=F _ _ h2;have:=M (0 < k) (l2_b (k+1)-l2_b k);have:=K (0 < k) _ _ h1
   on_goal 3=>simp only[he,ite_false];have:=R _ _ (by omega:22684-l2_b (k+2)<22684-l2_b (k+1));have:=F _ _ (by omega:22684-l2_b (k+1)<22684-l2_b k);have:=K (0 < k) _ _ (by omega:22684-l2_b (k+1)<22684-l2_b k);have:=M (0 < k) (l2_b (k+1)-l2_b k);have:=D (l2_b (k+2)-l2_b k);have:=l2_I (aE hk)
   all_goals simp only[Int.cast_sub,Int.cast_add,Int.cast_neg,Int.cast_zero,sub_div,add_div,neg_div,zero_div,abs_le];refine⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩<;>linarith
  have hr:=l2_aW hi;simp only[abs_le,div_eq_mul_inv] at hr eR iv ⊢;refine⟨?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩<;>linarith
 unfold l2_H l2_an;dsimp;rw[<- sub_nonneg,<- l2_ak];let S r:=∑i∈l2_h,y (i+r)^2
 have sh r (hr:r<=3):S r<=S 3:=by have h9:S 3=∑j∈range 790,y j^2:=by{symm;rw[show 790=3+787 from rfl,sum_range_add,l2_N fun j hj=>by have:=l2_s hj;interval_cases j<;>simp[z.1,z.2.1,z.2.2],zero_add];exact l2_j fun i _=>by rw[add_comm 3 i]};have r':S r<=∑j∈range (r+787),y j^2:=by{rw[sum_range_add,show S r=∑i∈l2_h,y (r+i)^2 from l2_j fun i _=>by rw[add_comm]];exact le_add_of_nonneg_left (sum_nonneg fun _ _=>l2_0 _)};rw[h9];exact le_trans r' (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _=>l2_0 _)
 have xy (d B a b:ℝ) (h:|d|<=B):-B*(a^2+b^2)<=2*d*a*b:=by{have:=l2_I h;nlinarith[l2_0 (a-b),l2_0 (a+b)]};refine le_trans (b:=∑i∈l2_h,((5/10^7:ℝ)*y (i+3)^2+(2/10^6)*(y (i+3)^2-y (i+2)^2)+(1/10^7)*(y (i+3)^2-y (i+1)^2)+(1/10^7)*(y (i+3)^2-y i^2))) ?_ (sum_le_sum fun i hi=>by obtain⟨h0,h1,h2,h3⟩:=rE (l2_s hi);have:=l2_aI h0 (l2_0 (y (i+3)));have:=xy _ _ (y (i+3)) (y (i+2)) h1;have:=xy _ _ (y (i+3)) (y (i+1)) h2;have:=xy _ _ (y (i+3)) (y i) h3;linarith)
 simp only[l2_8,l2_ak,<- mul_sum];have:0<=S 3:=sum_nonneg fun _ _=>l2_0 _;have:=sh 0 (by omega);have:=sh 1 (by omega);have:=sh 2 (by omega);dsimp[S] at *;linarith
private lemma l2_a3 (y:ℕ->ℝ)(z:l2_ax y):∑k∈l2_h,l2_J (k+3)*(∑i∈l2_h,l2_f (i+3) (k+3)*y (i+3))^2=l2_H (fun i=>(l2_r (i+3) (i+3),l2_r (i+3) (i+2),l2_r (i+3) (i+1),l2_r (i+3) i)) y:=by
 obtain⟨_,_,a,b,c,d,e,f⟩:=l2_aT;have Z i k (hk:k<3):l2_f (i+3) k=0:=by{unfold l2_f;split_ifs<;>first | omega | rfl | (have:i<=2:=by{omega};interval_cases i<;>first | omega | simp[l2_P,l2_4,l2_ay,a,b,c,d,e,f])};let F i j:=l2_r (i+3) (j+3)*y (i+3)*y (j+3);let T k:=l2_J k*(∑i∈l2_h,l2_f (i+3) k*y (i+3))^2
 have h1:∑k∈l2_h,T (k+3)=∑i∈l2_h,∑j∈l2_h,F i j:=by have q:∑k∈l2_h,T (k+3)=∑k∈range 790,T k:=by{symm;rw[show 790=3+787 from rfl,sum_range_add,l2_N fun k hk=>by simp[T,Z _ k (l2_s hk)],zero_add];exact l2_j fun k _=>by rw[add_comm 3 k]};rw[q];simp_rw[T,F,sq,sum_mul,mul_sum,l2_r,sum_mul];rw[sum_comm];refine l2_j fun i _=>?_;rw[sum_comm];exact l2_j fun j _=>l2_j fun k _=>by ring
 have S u v:l2_r u v=l2_r v u:=l2_j fun k _=>by ring
 have B u v (h:v+3 < u):l2_r u v=0:=l2_N fun k _=>by grind[l2_f]
 have t:∑i∈l2_h,∑j∈l2_h,F i j=∑i∈l2_h,(F i i+2*∑j∈range i,F i j):=by have P i (hi:i∈l2_h):∑j∈l2_h,F i j=F i i+(∑j∈range i,F i j)+∑j∈l2_h.filter (i < ·),F i j:=by{have:=l2_s hi;rw[<- sum_filter_add_sum_filter_not l2_h (i < ·),show l2_h.filter (fun j=>¬ i < j)=range (i+1) by ext j;simp[l2_h];omega,l2_v];ring};rw[l2_j P,l2_8,l2_8];have U:∑i∈l2_h,∑j∈l2_h.filter (i < ·),F i j=∑j∈l2_h,∑i∈range j,F j i:=by{simp_rw[sum_filter];rw[sum_comm];refine l2_j fun j hj=>?_;rw[<- sum_filter,show l2_h.filter (· < j)=range j by ext i;simp[l2_h];have:=l2_s hj;omega];exact l2_j fun i _=>by simp only[F,S];ring};rw[U,<- l2_8,<- l2_8];exact l2_j fun i _=>by ring
 change ∑k∈l2_h,T (k+3)=_;rw[h1,t];unfold l2_H l2_an;refine l2_j fun i _=>?_;have p:∑j∈range (i+3),l2_r (i+3) j*y (i+3)*y j=∑j∈range i,F i j:=by{rw[show i+3=3+i by omega,sum_range_add,l2_N fun j hj=>by have:=l2_s hj;interval_cases j<;>simp[z.1,z.2.1,z.2.2],zero_add];exact l2_j fun j _=>by simp only[F];rw[add_comm 3 i,add_comm 3 j]};rw[<- p,l2_v,l2_v,l2_v,l2_N fun j hj=>by rw[B (i+3) j (by have:=l2_s hj;omega)];ring];simp only[F];ring
private def l2_D (z:ℕ->ℝ)(i:ℕ):ℝ:=if 787<=i then 0 else z i-l2_f (i+4) (i+3)*l2_D z (i+1)-l2_f (i+5) (i+3)*l2_D z (i+2)-l2_f (i+6) (i+3)*l2_D z (i+3)
termination_by 787-i
theorem exists_100_positive_pl_directions
    (hsig : (13584 / 10000 : ℝ) < LiLiuCore.sigma LiLiuCore.N0 ∧
            LiLiuCore.sigma LiLiuCore.N0 < (13592 / 10000 : ℝ))
    (hnw : ∀ {u : ℝ}, 0 < u → u ≤ 1 → ∀ {q : ℚ}, u ≤ (q : ℝ) → q ≤ 1 →
            LiLiuCore.normWeight u ≤ (LiLiuCore.stepCapQ q : ℝ)) :
    ∃ (D : ℕ) (S : LiLiuCore.HatSystem D) (W : Fin 100 → Fin D → ℝ) (η : ℝ),
      0 < η ∧
      ∀ c : Fin 100 → ℝ,
        let f : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linComb (W r) u
        let df : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linCombD (W r) u
        η * (∑ r : Fin 100, c r ^ 2) ≤
          LiLiuCore.opForm f f - (LiLiuCore.sigma LiLiuCore.N0 / 27000) * LiLiuCore.normForm f df f df := by
 have pc n:(l2_d n).pc=((range n).filter (fun i=>1152921504606<=l2_t (i+3))).card:=by induction n with | zero=>rfl | succ n ih=>rw[range_add_one,filter_insert];change (if decide (1152921504606<=l2_t (n+3)) then(l2_d n).pc+1 else(l2_d n).pc)=_;simp only[l2_C];split_ifs<;>simp[card_insert_of_notMem,ih]
 obtain⟨P,q,w⟩:=exists_subset_card_eq (show 100<=(l2_h.filter (fun i=>1152921504606<=l2_t (i+3))).card by rw[<- pc];exact l2_aT.2.1);let e:=(P.equivFinOfCardEq w).symm;let v r:=(e r).1;have pL r:=l2_s (mem_filter.mp (q (e r).2)).1;have pI:Function.Injective v:=fun _ _ h=>e.injective (Subtype.ext h)
 have pD r:(9/10^7:ℝ)<=l2_J (v r+3):=by{have:(1152921504606:ℝ)<=l2_t (v r+3):=by{exact_mod_cast (mem_filter.mp (q (e r).2)).2};unfold l2_J;rw[le_div_iff₀ l2_aJ.1];have:l2_a=2^60:=by{norm_num[l2_a,l2_g,l2_m]};linarith};have bs (z:ℕ->ℝ) {k} (hk:k<787):∑i∈l2_h,l2_f (i+3) (k+3)*l2_D z i=z k:=by{have hz i (h:787<=i):l2_D z i=0:=by{rw[l2_D];simp[h]};have st:l2_D z k=z k-l2_f (k+4) (k+3)*l2_D z (k+1)-l2_f (k+5) (k+3)*l2_D z (k+2)-l2_f (k+6) (k+3)*l2_D z (k+3):=by{rw[l2_D];simp[show ¬(787<=k) by omega]};rw[sum_subset (range_mono (by omega:787<=790)) fun i _ h=>by rw[hz i (by simp at h;omega),mul_zero],l2_aN hk fun i _ _=>by grind[l2_f],show l2_f (k+3) (k+3)=1 by simp[l2_f]];simp only[show k+1+3=k+4 by omega,show k+2+3=k+5 by omega,show k+3+3=k+6 by omega];linarith}
 let yr r:=l2_D (fun k=>if k=v r then 1 else 0);let W:Fin 100->l2_E:=fun r p=>yr r (l2_am p.1);refine⟨787,l2_B,W,1/10^6,by norm_num,fun c=>?_⟩;dsimp;let y i:=if i<3 then 0 else ∑r,c r*yr r (i-3);let x:l2_E:=fun p=>y (l2_am p.1+3);have z:l2_ax y:=by{simp[l2_ax,y]}
 have hl (g:Fin 787->ℝ->ℝ):(fun u=>∑r,c r*∑p,W r p*g p u)=fun u=>∑p,x p*g p u:=by{ext u;simp_rw[mul_sum];rw[sum_comm];exact l2_j fun p _=>by simp[x,y,W,sum_mul,mul_assoc]};rw[show(fun u=>∑r,c r*l2_n (W r) u)=l2_n x from hl l2_B.hat,show(fun u=>∑r,c r*l2_R (W r) u)=l2_R x from hl l2_B.hatD]
 set f:=l2_n x;set df:=l2_R x;set s:=LiLiuCore.sigma N0;have hs:0 < s:=by{linarith[hsig.1]};have hQ:l2_H (l2_p s) y<=(opForm f f-(s/27000)*normForm f df f df)/s:=by{rw[<- l2_aV s y z];unfold opForm;rw[sub_div,sub_div,mul_div_cancel_left₀ _ hs.ne',l2_a1 x,l2_aU s x,show(s/27000)*normForm f df f df/s=normForm f df f df/27000 by field_simp,l2_ak];linarith[l2_a0 hnw x]}
 let g k:=∑r,c r*(if k=v r then 1 else 0);have hDs:∑k∈l2_h,l2_J (k+3)*(∑i∈l2_h,l2_f (i+3) (k+3)*y (i+3))^2=∑r,l2_J (v r+3)*c r^2:=by{have Ly k (hk:k<787):∑i∈l2_h,l2_f (i+3) (k+3)*y (i+3)=g k:=by{simp_rw[show ∀ i,y (i+3)=∑r,c r*yr r i by intro;simp[y],mul_sum];rw[sum_comm];exact l2_j fun r _=>by trans (c r*∑i∈l2_h,l2_f (i+3) (k+3)*yr r i);{rw[mul_sum];exact l2_j fun _ _=>by ring};rw[bs _ hk]};rw[l2_j fun k hk=>by rw[Ly k (l2_s hk)],<- sum_subset (show univ.image v⊆l2_h by intro k hk;rcases mem_image.mp hk with⟨r,_,rfl⟩;exact mem_range.mpr (pL r)) fun k _ hk=>by rw[show g k=0 from l2_N fun r _=>by simp[show k≠v r from fun h=>hk (mem_image.mpr ⟨r,mem_univ _,h.symm⟩)]];ring,sum_image fun _ _ _ _ h=>pI h];exact l2_j fun r _=>by simp[g,pI.eq_iff]}
 exact le_trans (l2_aI (by linarith[hsig.1]:(1/10^6:ℝ)<=(9/10^7)*s) (sum_nonneg fun _ _=>l2_0 _)) (by rw[mul_right_comm];exact(le_div_iff₀ hs).mp (le_trans (show(9/10^7:ℝ)*∑r,c r^2<=∑r,l2_J (v r+3)*c r^2 by rw[mul_sum];exact sum_le_sum fun r _=>l2_aI (pD r) (l2_0 _)) (by rw[<- hDs,l2_a3 y z];exact le_trans (l2_a2 hsig z) hQ)))
end
end LiLiuTrack2

namespace LiLiuTrack3
open scoped BigOperators Convolution Topology
open MeasureTheory Filter Set ContinuousLinearMap Function LiLiuCore
open Finset (sum_congr mul_sum sum_mul sum_add_distrib sum_div sum_comm sum_le_sum)
noncomputable section
private def l3_Q (f df g dg : ℝ → ℝ) := opForm f g - sigma N0 / 27000 * normForm f df g dg
private abbrev l3_S {m : ℕ} (c : Fin m → ℝ) (X : Fin m → Fin m → ℝ) := ∑ a, ∑ b, c a * c b * X a b
private abbrev l3_L (f df : ℝ → ℝ) (u : ℝ) := f u / 2 - u * df u
private abbrev l3_μ := volume.restrict (Ioo (0 : ℝ) 1)
private def l3_B (f : ℝ → ℝ) (M : ℝ) := Measurable f ∧ ∀ u, |f u| ≤ M
private def l3_I (f : ℝ → ℝ) (M : ℝ) := Measurable f ∧ ∀ u ∈ Ioo 0 1, |f u| ≤ M
private def l3_b (n : ℕ) : ContDiffBump (0 : ℝ) :=
 ⟨(45368 * ((n : ℝ) + 2))⁻¹, (22684 * ((n : ℝ) + 2))⁻¹, by positivity, inv_strictAnti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
private abbrev l3_p (n : ℕ) := (l3_b n).normed volume
private abbrev l3_m (n : ℕ) (f : ℝ → ℝ) := convolution (l3_p n) f (lsmul ℝ ℝ) volume
private lemma l3_h {a b c : ℝ} (h1 : a < b) (h2 : b < c) :
 Continuous (hatFn a b c) ∧ l3_B (hatFn a b c) 1 ∧ ∃ M, l3_B (hatDeriv a b c) M := by
 have d1 := sub_pos.2 h1; have d2 := sub_pos.2 h2
 have hc : Continuous (hatFn a b c) := by
  suffices hatFn a b c = fun u => max 0 (min ((u - a) / (b - a)) ((c - u) / (c - b))) by rw [this]; fun_prop
  ext u; unfold hatFn; split_ifs with x y
  (rw [min_eq_left ((div_le_div_iff₀ d1 d2).2 (by nlinarith)), max_eq_right (div_nonneg (by linarith) d1.le)]); (rw [min_eq_right ((div_le_div_iff₀ d2 d1).2 (by nlinarith)), max_eq_right (div_nonneg (by linarith) d2.le)])
  symm; apply max_eq_left; rcases le_or_gt u a with h | h; exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) d1.le)
  have z := not_le.1 fun z => x ⟨h, z⟩; exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith [not_lt.1 fun w => y ⟨z, w⟩]) d2.le)
 refine ⟨hc, ⟨hc.measurable, fun u => ?_⟩, 1 / (b - a) + 1 / (c - b),
  Measurable.ite measurableSet_Ioo measurable_const (Measurable.ite measurableSet_Ioo measurable_const measurable_const), fun u => ?_⟩
 · unfold hatFn; split_ifs; (rw [abs_of_nonneg (div_nonneg (by linarith) d1.le)]; exact (div_le_one d1).2 (by linarith)); (rw [abs_of_nonneg (div_nonneg (by linarith) d2.le)]; exact (div_le_one d2).2 (by linarith)); simp
 · unfold hatDeriv; split_ifs; (rw [abs_of_pos (one_div_pos.2 d1)]; linarith [one_div_pos.2 d2]); (rw [neg_div, abs_neg, abs_of_pos (one_div_pos.2 d2)]; linarith [one_div_pos.2 d1]); rw [abs_zero]; positivity
private lemma l3_c {f : ℝ → ℝ} {M} (h : l3_B f M) (n : ℕ) (x : ℝ) :
 Integrable (fun t => l3_p n t * f (x - t)) ∧ |l3_m n f x| ≤ M := by
 let b := l3_b n; have g := (b.integrable_normed (μ := volume)).mul_const M
 have q t : |l3_p n t * f (x - t)| ≤ l3_p n t * M := by
  rw [abs_mul, abs_of_nonneg (b.nonneg_normed t)]; exact mul_le_mul_of_nonneg_left (h.2 _) (b.nonneg_normed t)
 have i := g.mono' (b.continuous_normed.measurable.mul (h.1.comp (measurable_const.sub measurable_id))).aestronglyMeasurable
  (ae_of_all _ fun t => (Real.norm_eq_abs _).trans_le (q t))
 exact ⟨i, abs_integral_le_integral_abs.trans (by simpa [integral_mul_const, b.integral_normed (μ := volume)] using integral_mono i.abs g q)⟩
private lemma l3_d {a b c : ℝ} (h1 : a < b) (h2 : b < c) (n : ℕ) (x : ℝ) :
 HasDerivAt (l3_m n (hatFn a b c)) (l3_m n (hatDeriv a b c) x) x := by
 have i := l3_h h1 h2; have q : ContDiff ℝ 2 (l3_p n) := (l3_b n).contDiff_normed
 refine (?_ : _ = l3_m n (hatDeriv a b c) x) ▸
  (l3_b n).hasCompactSupport_normed.hasDerivAt_convolution_left _ (q.of_le one_le_two) i.1.locallyIntegrable x
 symm; rw [l3_m, convolution_eq_swap, convolution_eq_swap]; simp only [lsmul_apply, smul_eq_mul]
 let ψ := l3_p n; have := q.continuous; have := q.continuous_deriv one_le_two
 let A (p y : ℝ) := ψ (x - y) * p; let B (p r y : ℝ) := deriv ψ (x - y) * (p * y + r)
 have S (φ g1 g2 : ℝ → ℝ) (he : ∀ y ≠ b, φ y = (Ioo a b).indicator g1 y + (Ioo b c).indicator g2 y)
  (r : Continuous g1 := by fun_prop) (s : Continuous g2 := by fun_prop) : ∫ y, φ y = (∫ y in a..b, g1 y) + ∫ y in b..c, g2 y := by
  have o {g : ℝ → ℝ} (hg : Continuous g) {u v} : Integrable ((Ioo u v).indicator g) := (integrable_indicator_iff measurableSet_Ioo).2 (hg.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  rw [integral_congr_ae (eventuallyEq_iff_exists_mem.2 ⟨{b}ᶜ, compl_mem_ae_iff.2 (measure_singleton b), he⟩), integral_add (o r) (o s)]; simp_rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo]; rw [← intervalIntegral.integral_of_le h1.le, ← intervalIntegral.integral_of_le h2.le]
 have I u v p r : (∫ y in u..v, A p y) - ∫ y in u..v, B p r y = ψ (x - v) * (p * v + r) - ψ (x - u) * (p * u + r) := by
  have ci {g : ℝ → ℝ} (h : Continuous g := by fun_prop) : IntervalIntegrable g volume u v := h.intervalIntegrable u v
  rw [← intervalIntegral.integral_sub ci ci]; refine intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => ψ (x - t) * (p * t + r)) (fun y _ => ?_) ci
  convert (((q.differentiable two_ne_zero (x - y)).hasDerivAt.comp y ((hasDerivAt_const y x).sub (hasDerivAt_id y))).fun_mul (((hasDerivAt_id y).const_mul p).add_const r)) using 1; (ext; rfl); dsimp [A, B, ψ]; ring
 let e := 1 / (b - a); let f := -1 / (c - b)
 rw [S _ (A e) (A f) fun y _ => by unfold hatDeriv; simp only [A, e, f, indicator, mem_Ioo]; split_ifs <;> linarith,
  S _ (B e (-a * e)) (B f (c * -f)) fun y z => by
   unfold hatFn; simp only [B, e, f, indicator, mem_Ioo]; rcases lt_or_gt_of_ne z with w | w; (simp [w, w.le, not_lt.2 w.le]; split_ifs <;> ring); simp [w, not_le.2 w, not_lt.2 w.le]; split_ifs <;> ring]
 apply sub_eq_zero.1; rw [add_sub_add_comm, I, I]; dsimp [e, f]; have := (sub_pos.2 h1).ne'; have := (sub_pos.2 h2).ne'; field_simp; ring
private lemma l3_l {f df : ℝ → ℝ} {M Md} (a : l3_B f M) (b : l3_B df Md) : l3_I (l3_L f df) (M / 2 + Md) :=
 ⟨by have := a.1; have := b.1; unfold l3_L; fun_prop, fun u c => (abs_sub _ _).trans <| by
  rw [abs_div, abs_two, abs_mul, abs_of_pos c.1]; nlinarith [a.2 u, b.2 u, c.2, abs_nonneg (df u)]⟩
private lemma l3_w {w p q : ℝ → ℝ} {A B} (a : l3_I w 1) (b : l3_I p A) (c : l3_I q B) :
 AEStronglyMeasurable (fun x => w x * p x * q x) l3_μ ∧ ∀ᵐ x ∂l3_μ, ‖w x * p x * q x‖ ≤ A * B :=
 ⟨(by have := a.1; have := b.1; have := c.1; fun_prop : Measurable _).aestronglyMeasurable,
  (ae_restrict_iff' measurableSet_Ioo).2 <| ae_of_all _ fun x y => by
   rw [Real.norm_eq_abs, abs_mul, abs_mul]
   exact (mul_le_mul (mul_le_mul (a.2 x y) (b.2 x y) (abs_nonneg _) zero_le_one) (c.2 x y) (abs_nonneg _) (by linarith [abs_nonneg (p x), b.2 x y])).trans_eq (by ring)⟩
private lemma l3_t {w p q : ℝ → ℝ} {P Q : ℕ → ℝ → ℝ} {A B} (a : l3_I w 1) (b : ∀ n, l3_I (P n) A) (c : ∀ n, l3_I (Q n) B)
 (d : ∀ᵐ u ∂l3_μ, Tendsto (fun n => P n u) atTop (𝓝 (p u))) (e : ∀ᵐ u ∂l3_μ, Tendsto (fun n => Q n u) atTop (𝓝 (q u))) :
 Tendsto (fun n => ∫ u, w u * P n u * Q n u ∂l3_μ) atTop (𝓝 (∫ u, w u * p u * q u ∂l3_μ)) := by
 refine tendsto_integral_of_dominated_convergence (fun _ => A * B) (fun n => (l3_w a (b n) (c n)).1)
  (integrableOn_const measure_Ioo_lt_top.ne) (fun n => (l3_w a (b n) (c n)).2) ?_
 filter_upwards [d, e] with u x y using (x.const_mul _).mul y
private lemma l3_f {m : ℕ} (hm : 0 < m) {η} {A : _ → _ → ℝ} {N : ℕ → _ → _ → ℝ} (hη : 0 < η) (V : ∀ a b, Tendsto (fun n => N n a b) atTop (𝓝 (A a b))) :
 ∃ n, ∀ c : Fin m → ℝ, c ≠ 0 → η * ∑ r, c r ^ 2 ≤ l3_S c A → 0 < l3_S c (N n) := by
 have := Nat.cast_pos (α := ℝ).2 hm; let ε := η / (2 * (m : ℝ))
 obtain ⟨n, hn⟩ := (eventually_all.2 fun a => eventually_all.2 fun b => Metric.tendsto_nhds.1 (V a b) ε (by positivity)).exists
 refine ⟨n, fun c h0 hc => ?_⟩
 have e1 : l3_S c A ≤ l3_S c (N n) + η / 2 * ∑ r, c r ^ 2 :=
  (sum_le_sum fun a _ => sum_le_sum fun b _ => show _ ≤ c a * c b * N n a b + ε / 2 * (c a ^ 2 + c b ^ 2) by
   have h := hn a b; rw [Real.dist_eq] at h; have := abs_lt.1 h; nlinarith [sq_nonneg (c a + c b), sq_nonneg (c a - c b)]).trans_eq <| by
   simp_rw [sum_add_distrib, mul_add, sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]; dsimp only [ε]; field_simp; ring
 obtain ⟨r, hr⟩ := ne_iff.1 h0
 have hs := mul_pos hη (lt_of_lt_of_le (sq_pos_of_ne_zero hr) (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ r)))
 generalize l3_S c A = u, l3_S c (N n) = v, (∑ i, c i ^ 2) = w at hc e1 hs ⊢; linarith
theorem mollify_100_positive_smooth_directions
    (hnw : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ LiLiuCore.normWeight u ∧ LiLiuCore.normWeight u ≤ 1)
    (hsig_pos : 0 < LiLiuCore.sigma LiLiuCore.N0)
    {D : ℕ} (S : LiLiuCore.HatSystem D) (W : Fin 100 → Fin D → ℝ) {η : ℝ} (hη : 0 < η)
    (hcoerc : ∀ c : Fin 100 → ℝ,
      let f : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linComb (W r) u
      let df : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linCombD (W r) u
      η * (∑ r : Fin 100, c r ^ 2) ≤
        LiLiuCore.opForm f f - (LiLiuCore.sigma LiLiuCore.N0 / 27000) * LiLiuCore.normForm f df f df) :
    ∃ g : Fin 100 → ℝ → ℝ,
      (∀ r : Fin 100, ContDiff ℝ 6 (g r)) ∧
      (∀ r : Fin 100, Function.support (g r) ⊆ Set.Icc ((1 : ℝ) / LiLiuCore.N0) (1 - (1 : ℝ) / LiLiuCore.N0)) ∧
      ∀ c : Fin 100 → ℝ, c ≠ 0 →
        let F : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * g r u
        0 < LiLiuCore.opForm F F - (LiLiuCore.sigma LiLiuCore.N0 / 27000) * LiLiuCore.normForm F (deriv F) F (deriv F) := by
 have _ := hsig_pos; have hm : 0 < (100 : ℕ) := by omega
 revert W hcoerc hm; generalize (100 : ℕ) = m; intro W hcoerc hm
 let f r := S.linComb (W r); let d r := S.linCombD (W r); let G n r := l3_m n (f r); let H n r := l3_m n (d r)
 have w1 : l3_I (fun _ => 1) 1 := ⟨measurable_const, fun _ _ => by norm_num⟩
 have w0 : l3_I normWeight 1 := ⟨by
  let g u := (N0 : ℝ) * u; let a := alpha N0; have p (z : ℝ) := (measurable_const.mul measurable_id : Measurable g).pow (measurable_const (a := z))
  have := p (2 * a); have := p (-2 * (beta - a))
  exact (by fun_prop : Measurable fun u => g u ^ (2 * a) / (2 * Real.pi * (1 + g u ^ (-2 * (beta - a))))),
  fun x y => by rw [abs_of_nonneg (hnw x y).1]; exact (hnw x y).2⟩
 let k j h : ℝ := S.knot ⟨j, h⟩
 have K (i : Fin D) : 2 / N0 ≤ k i.1 (by omega) ∧ k i.1 (by omega) < k (i.1 + 1) (by omega) ∧
  k (i.1 + 1) (by omega) < k (i.1 + 2) (by omega) ∧ k (i.1 + 2) (by omega) ≤ 1 - 2 / N0 := by
  have m := S.knot_strict; have h0 : k 0 (by omega) = 2 / N0 := by simp [k, S.knot_lo]
  have h1 : k (D + 1) (by omega) = 1 - 2 / N0 := by simp [k, S.knot_hi, N0]; norm_num
  rw [← h1, ← h0]; dsimp only [k]
  exact ⟨by exact_mod_cast m.monotone (Fin.zero_le _), by exact_mod_cast m (Fin.mk_lt_mk.2 (by omega)),
   by exact_mod_cast m (Fin.mk_lt_mk.2 (by omega)), by exact_mod_cast m.monotone (Fin.mk_le_mk.2 (by omega))⟩
 have I i := l3_h (K i).2.1 (K i).2.2.1; choose B J using fun i => (I i).2.2
 have C r : Continuous (f r) := by unfold f HatSystem.linComb; exact continuous_finsetSum _ fun i _ => continuous_const.mul (I i).1
 have P (g : Fin D → ℝ → ℝ) {C : Fin D → ℝ} (h : ∀ i, l3_B (g i) (C i)) r :
  l3_B (fun u => ∑ i, W r i * g i u) (∑ i, |W r i| * C i) ∧ ∀ n x, l3_m n (fun u => ∑ i, W r i * g i u) x = ∑ i, W r i * l3_m n (g i) x :=
  ⟨⟨Finset.measurable_sum _ fun i _ => measurable_const.mul (h i).1, fun u => (Finset.abs_sum_le_sum_abs _ _).trans <|
   sum_le_sum fun i _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((h i).2 u) (abs_nonneg _)⟩, fun n x => by
   unfold l3_m convolution; simp only [lsmul_apply, smul_eq_mul]; simp_rw [mul_sum, mul_left_comm (l3_p n _)]
   rw [integral_finsetSum _ fun i _ => ((l3_c (h i) n x).1).const_mul _]; exact sum_congr rfl fun _ _ => integral_const_mul _ _⟩
 have F1 := P S.hat fun i => (I i).2.1; have D1 := P S.hatD J
 have S1 n r : ContDiff ℝ 6 (G n r) := (l3_b n).hasCompactSupport_normed.contDiff_convolution_left _ (l3_b n).contDiff_normed (C r).locallyIntegrable
 have E n r x : HasDerivAt (G n r) (H n r x) x := by
  unfold G H f d HatSystem.linComb HatSystem.linCombD; rw [funext ((F1 r).2 n), (D1 r).2 n x]; exact HasDerivAt.fun_sum fun i _ => (l3_d (K i).2.1 (K i).2.2.1 n x).const_mul (W r i)
 have G1 n r : l3_B (G n r) _ := ⟨(S1 n r).continuous.measurable, (l3_c (F1 r).1 n · |>.2)⟩
 have H1 n r : l3_B (H n r) _ := ⟨by rw [funext fun x => (E n r x).deriv.symm]; exact ((S1 n r).continuous_deriv (by norm_num)).measurable, (l3_c (D1 r).1 n · |>.2)⟩
 have R : Tendsto (fun n => (l3_b n).rOut) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp ((tendsto_atTop_add_const_right _ (2 : ℝ) tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity : (0 : ℝ) < 22684))
 have T r := ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) R (C r)
 have U r : ∀ᵐ u ∂l3_μ, _ := ae_restrict_of_ae <| ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable (K := 2)
  R (.of_forall fun n => le_of_eq (by simp [l3_b]; ring))
  ((memLp_top_of_bound (D1 r).1.1.aestronglyMeasurable _ (ae_of_all _ fun u => (Real.norm_eq_abs _).trans_le ((D1 r).1.2 u))).locallyIntegrable le_top)
 have b1 {g M} (h : l3_B g M) : l3_I g M := ⟨h.1, fun _ _ => h.2 _⟩
 have b2 {g M} (h : l3_B g M) : l3_I (fun u => g (1 - u)) M := ⟨h.1.comp (measurable_const.sub measurable_id), fun _ _ => h.2 _⟩
 let A a b := l3_Q (f a) (d a) (f b) (d b); let N n a b := l3_Q (G n a) (H n a) (G n b) (H n b)
 have V a b : Tendsto (fun n => N n a b) atTop (𝓝 (A a b)) := by
  have h1 := l3_t w1 (fun n => b1 (G1 n a)) (fun n => b2 (G1 n b)) (ae_of_all _ (T a)) (ae_of_all _ fun u => T b (1 - u))
  simp only [one_mul] at h1; have L r := (U r).mono fun u z => ((T r u).div_const 2).sub (z.const_mul u)
  exact ((h1.const_mul _).sub ((tendsto_finsetSum _ fun _ _ => ((T a _).const_mul _).mul (T b _)).div_const _)).sub
   ((l3_t w0 (fun n => l3_l (G1 n a) (H1 n a)) (fun n => l3_l (G1 n b) (H1 n b)) (L a) (L b)).const_mul _)
 obtain ⟨n, hn⟩ := l3_f hm hη V
 refine ⟨G n, S1 n, fun r x hx => ?_, fun c h0 => ?_⟩
 · rcases mem_add.1 (support_convolution_subset _ hx) with ⟨t, t0, y, hy, rfl⟩
   rw [(l3_b n).support_normed_eq, Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at t0
   have y1 : 2 / (N0 : ℝ) ≤ y ∧ y ≤ 1 - 2 / N0 := by
    by_contra n0; refine hy (Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_)
    have := K i; rcases not_and_or.1 n0 with h | h <;> unfold HatSystem.hat hatFn <;> split_ifs <;> linarith
   have := abs_le.1 (t0.le.trans (inv_anti₀ (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) n]) : (l3_b n).rOut ≤ 22684⁻¹))
   dsimp [N0] at y1 ⊢; exact ⟨by linarith [y1.1], by linarith [y1.2]⟩
 · intro F; change 0 < l3_Q F _ F _; let s (g : Fin m → ℝ → ℝ) u := ∑ r, c r * g r u
   have e0 z (u v : Fin m → ℝ) : z * (∑ a, c a * u a) * ∑ b, c b * v b = ∑ a, ∑ b, c a * c b * (z * u a * v b) := by
    rw [mul_sum (a := z), sum_mul]; exact sum_congr rfl fun _ _ => by rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
   have q0 {h dh : Fin m → ℝ → ℝ} {M1 M2 : _ → ℝ} (a : ∀ r, l3_B (h r) (M1 r)) (b : ∀ r, l3_B (dh r) (M2 r)) :
    l3_Q (s h) (s dh) (s h) (s dh) = l3_S c fun i j => l3_Q (h i) (dh i) (h j) (dh j) := by
    have bi {w u v} {X Y : Fin m → ℝ} (v2 : l3_I w 1) (x : ∀ i, l3_I (u i) (X i)) (y : ∀ j, l3_I (v j) (Y j)) :
     ∫ z, w z * s u z * s v z ∂l3_μ = l3_S c fun i j => ∫ z, w z * u i z * v j z ∂l3_μ := by
     have i0 i j := (integrableOn_const measure_Ioo_lt_top.ne).mono' (l3_w v2 (x i) (y j)).1 (l3_w v2 (x i) (y j)).2
     simp_rw [s, e0]; rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (i0 i j).const_mul _]
     exact sum_congr rfl fun i _ => by rw [integral_finsetSum _ fun j _ => (i0 i j).const_mul _]; exact sum_congr rfl fun _ _ => integral_const_mul _ _
    have bf {t : Finset ℕ} {w : _ → ℝ} {u v : Fin m → ℕ → ℝ} :
     (∑ m ∈ t, w m * (∑ i, c i * u i m) * ∑ j, c j * v j m) / N0 = l3_S c fun i j => (∑ m ∈ t, w m * u i m * v j m) / N0 := by
     simp_rw [e0, sum_div]; rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [sum_comm]; exact sum_congr rfl fun _ _ => by simp_rw [mul_div_assoc, ← mul_sum]
    unfold l3_Q opForm normForm; have l0 u : l3_L (s h) (s dh) u = s (fun i => l3_L (h i) (dh i)) u := by
     unfold l3_L; dsimp only [s]; rw [sum_div, mul_sum, ← Finset.sum_sub_distrib]; exact sum_congr rfl fun _ _ => by ring
    have I0 := bi w1 (fun i => b1 (a i)) (fun j => b2 (a j)); simp_rw [l0, bi w0 (fun i => l3_l (a i) (b i)) (fun j => l3_l (a j) (b j))]
    dsimp only [s] at I0 ⊢; simp only [one_mul] at I0; simp_rw [I0, bf]; unfold l3_S; simp_rw [mul_sum, ← Finset.sum_sub_distrib]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
   rw [show deriv F = s (H n) from funext fun u => (HasDerivAt.fun_sum fun r _ => (E n r u).const_mul (c r)).deriv, q0 (G1 n) (H1 n)]
   exact hn c h0 ((hcoerc c).trans_eq (q0 (h := f) (dh := d) (fun r => (F1 r).1) (fun r => (D1 r).1)))
theorem rankAtLeast_of_real_positive_subspace
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (T : E →L[ℂ] E) (basis : HilbertBasis ℕ ℂ E) (mu : ℕ → ℝ)
    (hdiag : ∀ j : ℕ, T (basis j) = (↑(mu j) : ℂ) • basis j)
    (hsum : Summable (fun j : ℕ => mu j ^ 2))
    {l : ℕ} {t : ℝ} (ht : 0 < t)
    (v : Fin l → E)
    (hreal_inner : ∀ a b : Fin l, (inner ℂ (v a) (v b)).im = 0)
    (hreal_T : ∀ a b : Fin l, (inner ℂ (v a) (T (v b))).im = 0)
    (hpos : ∀ c : Fin l → ℝ, c ≠ 0 →
      let w : E := ∑ a : Fin l, (c a : ℂ) • v a
      t * ‖w‖ ^ 2 < (inner ℂ w (T w)).re) :
    LiLiuCore.rankAtLeast mu l t := by
 classical
 have F : Set.Finite {j | t < mu j} := by
  obtain ⟨M, m⟩ := eventually_atTop.1 (hsum.tendsto_atTop_zero.eventually (gt_mem_nhds (sq_pos_of_pos ht)))
  exact (finite_lt_nat M).subset fun j (hj : t < mu j) => not_le.1 fun h => by nlinarith [m j h]
 let S := F.toFinset; by_cases L : l ≤ S.card
 · obtain ⟨f⟩ := Embedding.nonempty_of_card_le (α := Fin l) (β := S) (by simpa using L); exact ⟨fun i => (f i).1, fun _ _ h => f.injective (Subtype.ext h), fun i => F.mem_toFinset.1 (f i).2⟩
 · let Φ : (Fin l → ℂ) →ₗ[ℂ] S → ℂ := ⟨⟨fun c j => inner ℂ (basis j.1) (∑ a, c a • v a), fun _ _ => by ext; simp [add_smul, sum_add_distrib]⟩, fun _ _ => by ext; simp [mul_smul, ← Finset.smul_sum]⟩
   obtain ⟨a, b, P, N⟩ := not_injective_iff.1 fun hi : Injective Φ => L <| by simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hi
   let c := a - b; let R x := (c x).re; let I x := (c x).im; let z (x : Fin l → ℝ) : E := ∑ i, (x i : ℂ) • v i; let w : E := ∑ i, c i • v i; let q (B : E →L[ℂ] E) u := (inner ℂ u (B u)).re
   have U B (h : ∀ i j, (inner ℂ (v i) (B (v j))).im = 0) : q B w = q B (z R) + q B (z I) := by
    simp only [q, w, z, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right, mul_sum, Complex.re_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp [R, I, h j i]
   let r := basis.repr w; have V : HasSum (fun j => mu j * ‖r j‖ ^ 2) _ :=
    ((((basis.hasSum_repr w).map T T.continuous).map (innerSL ℂ w) (innerSL ℂ w).continuous).map Complex.reCLM Complex.reCLM.continuous).congr_fun fun j => by
     simp only [comp_apply, Complex.reCLM_apply, innerSL_apply_apply, map_smul, hdiag, smul_smul]; rw [← inner_conj_symm, ← basis.repr_apply_apply]; simp [r, Complex.sq_norm, Complex.normSq_apply]; ring
   have W : q T w ≤ t * ‖w‖ ^ 2 := hasSum_le (fun j => by
    by_cases J : j ∈ S; (have : r j = Φ c ⟨j, J⟩ := basis.repr_apply_apply w j; simp [this, c, P]); exact mul_le_mul_of_nonneg_right (not_lt.1 fun h => J (F.mem_toFinset.2 h)) (sq_nonneg _)) V
    ((by simpa [r, basis.repr.norm_map w, Real.rpow_two] using lp.hasSum_norm two_pos r : HasSum (fun j => ‖r j‖ ^ 2) _).mul_left t)
   have X (u : E) : ‖u‖ ^ 2 = (inner ℂ u u).re := by rw [inner_self_eq_norm_sq_to_K]; norm_cast
   have Q x : t * ‖z x‖ ^ 2 ≤ q T (z x) := if K : x = 0 then by simp [q, z, K] else (hpos x K).le
   rw [show ‖w‖ ^ 2 = ‖z R‖ ^ 2 + ‖z I‖ ^ 2 by simpa [q, X] using U (.id ℂ E) hreal_inner, U T hreal_T] at W
   rcases ne_or_eq R 0 with Y | Y; linarith [hpos R Y, Q I]; linarith [Q R, hpos I fun Z => sub_ne_zero.2 N (funext fun i => Complex.ext (congrFun Y i) (congrFun Z i))]
end
end LiLiuTrack3

namespace LiLiuTrack4
open MeasureTheory Set Complex Filter LiLiuCore ConditionalGoldbach ConditionalGoldbach.FiniteModel GoldbachSpectral435
open scoped ComplexConjugate
noncomputable section
private lemma l4_p:0 < N0:=by decide
private instance l4_nz:NeZero N0:=⟨by decide⟩
private abbrev l4_W:=FiniteModelWeight
private abbrev l4_a:=ConditionalGoldbach.alpha N0
private abbrev l4_b:=ConditionalGoldbach.beta
private abbrev l4_v:=ArithmeticFunction.vonMangoldt
private abbrev l4_t:=testVector N0 N0 l4_p
private lemma l4_g (N:ℕ):GRH N:=fun d hd _ χ hp ρ h0 h1 hz => by
 have:NeZero d:=hd;exact LFunction_eq_zero_re_of_isPrimitive d χ hp ρ h0 h1 hz
private lemma l4_rg {a b:ℝ} {P:Prop} (h:∀ {x y:ℝ},x=a → y=b → x < y → P):a < b → P :=
 h rfl rfl
private lemma l4_lc {x y a b:ℝ} (ha:y=a) (hb:x=b) (h:a ≤ b):y ≤ x:=by
 subst ha;subst hb;exact h
private lemma l4_um {a b:ℝ} (h:0 < a - b):∃ v:ℝ,v=a ∧ b < v :=
 ⟨a,rfl,sub_pos.mp h⟩
private lemma l4_d (N:ℕ) [NeZero N] (hE:Even N) (h4:4 ≤ N) (f:ℝ → ℝ) (sf:l4_W f) :
 ((2/(N.totient:ℂ))*∑ χ ∈ oddCharacters N,
  characterSample χ N (companion f)*characterSample (star χ) N (companion f)) -
 (∑' j:ℕ,diagCoeff N j*(companion f ((j+1:ℕ)/(N:ℝ)):ℂ)^2) =
 -(((∑ n ∈ (Finset.Ioo 0 N).filter (·.Coprime N),
  l4_v n*l4_v (N-n)*f (n/N)*f ((N-n:ℕ)/N))/N:ℝ):ℂ):=by
 have p:0 < N:=NeZero.pos N
 have r:(0:ℝ) < N:=by exact_mod_cast p
 have h0c:¬Nat.Coprime 0 N:=by rw [Nat.coprime_zero_left];omega
 rw [gram_projected N N hE h4 p f f sf sf]
 let R:=Finset.range
 let A (n:ℕ):ℂ:=sampleValue N n f
 let D (m:ℕ):ℂ:=if m.Coprime N then A m ^ 2 else 0
 let O (m:ℕ):ℂ:=if m.Coprime N then A m*A (N-m) else 0
 trans ((∑ m ∈ R N,D m) - ∑ m ∈ R N,O m) - ∑ m ∈ R N,D m
 · congr 1
   · unfold projected;rw [← Finset.sum_sub_distrib]
     refine Finset.sum_congr rfl fun m hm => ?_
     have ml:=Finset.mem_range.mp hm
     by_cases mc:m.Coprime N
     · have m0:m ≠ 0:=fun h => h0c (h ▸ mc)
       rw [Finset.sum_congr rfl fun n hn => show A m*A n*selectOdd N n m =
        (if n=m then A m*A n else 0) - if n=N-m then A m*A n else 0 by
        have nl:=Finset.mem_range.mp hn
        unfold selectOdd;rw [lemma_3_1_odd_orthogonality N hE h4 n m]
        have e1:((n:ZMod N)=(m:ZMod N)) ↔ n=m:=by
         rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt nl,Nat.mod_eq_of_lt ml]
        have e2:((n:ZMod N) = -(m:ZMod N)) ↔ n=N-m:=by
         rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,ZMod.natCast_eq_zero_iff]
         refine ⟨?_,fun h => ⟨1,by omega⟩⟩;rintro ⟨q,hq⟩
         have:q < 2:=by nlinarith
         rcases (by omega:q=0 ∨ q=1) with rfl | rfl <;> simp at hq <;> omega
        simp only [e1,e2,Nat.coprime_mul_iff_left]
        by_cases nc:n.Coprime N
        · rw [ite_eq_left ⟨nc,mc⟩];split_ifs <;> ring
        · simp [nc,show n ≠ m by rintro rfl;exact nc mc,
           show n ≠ N-m by rintro rfl;exact nc ((Nat.coprime_self_sub_left ml.le).mpr mc)]]
       simp only [D,O,ite_eq_left mc,Finset.sum_sub_distrib,Finset.sum_ite_eq',
        Finset.mem_range.mpr ml,Finset.mem_range.mpr (show N-m < N by omega),ite_true,sq]
     · simp only [D,O,mc,ite_false,sub_zero]
       refine Finset.sum_eq_zero fun n _ => ?_
       unfold selectOdd;rw [lemma_3_1_odd_orthogonality N hE h4 n m,
        ite_eq_right fun h => mc (Nat.coprime_mul_iff_left.mp h).2,mul_zero]
   · rw [tsum_eq_sum (s:=R (N-1)) fun j hj => by
      have fz:f (((j+1:ℕ):ℝ)/N)=0:=by
       by_contra h;exact not_lt_of_ge ((one_le_div r).mpr
        (by exact_mod_cast (show N ≤ j+1 by simp [R] at hj;omega))) (sf.mem_support_unit h).2
      rw [companion,fz];simp]
     conv_rhs => rw [show N=N-1+1 by omega,Finset.sum_range_succ']
     simp only [D,h0c,ite_false,add_zero]
     refine Finset.sum_congr rfl fun j _ => ?_
     unfold diagCoeff companion
     by_cases hc:(j+1).Coprime N
     · rw [ite_eq_left hc,ite_eq_left hc];dsimp only [A,sampleValue,mangoldt]
       have hj:(0:ℝ) < (j+1:ℕ):=by positivity
       rw [← ofReal_natCast (j+1)];norm_cast
       rw [mul_pow,Real.sq_sqrt (div_pos hj r).le,div_pow,mul_pow,Real.sq_sqrt r.le]
       field_simp [hj.ne',r.ne']
     · simp [hc]
 · rw [sub_sub_cancel_left,neg_inj]
   let B (m:ℕ):ℝ:=l4_v m*l4_v (N-m)*f (m/N)*f ((N-m:ℕ)/N)
   rw [Finset.sum_filter,Finset.sum_subset (s₂:=R N)
    (fun m hm => Finset.mem_range.mpr (Finset.mem_Ioo.mp hm).2) fun m hm h => by
     obtain rfl:m=0:=by
      by_contra h0;exact h (Finset.mem_Ioo.mpr ⟨Nat.pos_of_ne_zero h0,Finset.mem_range.mp hm⟩)
     simp [h0c],ofReal_div,ofReal_sum,Finset.sum_div]
   refine Finset.sum_congr rfl fun m _ => ?_
   by_cases hc:m.Coprime N
   · dsimp only [O];rw [ite_eq_left hc,ite_eq_left hc];dsimp only [A,B,l4_v,sampleValue,mangoldt]
     norm_cast;rw [div_mul_div_comm,Real.mul_self_sqrt r.le];ring
   · simp [O,hc]
end
theorem refutation_main
    (hwit : Even LiLiuCore.N0 ∧ Real.exp 10 < (LiLiuCore.N0 : ℝ) ∧
      LiLiuCore.kFun LiLiuCore.N0 = 100 ∧
      10 < Real.log (LiLiuCore.N0 : ℝ) ∧ Real.log (LiLiuCore.N0 : ℝ) < 251 / 25) :
    LiLiuCore.splitMass LiLiuCore.N0 < LiLiuCore.sigma LiLiuCore.N0 / 12 →
    ((13584 / 10000 : ℝ) < LiLiuCore.sigma LiLiuCore.N0 ∧
      LiLiuCore.sigma LiLiuCore.N0 < (13592 / 10000 : ℝ)) →
    LiLiuCore.sigma LiLiuCore.N0 / (4 * Real.sqrt (LiLiuCore.U 100)) <
      LiLiuCore.sigma LiLiuCore.N0 / 27000 →
    (∀ {u : ℝ}, 0 < u → u ≤ 1 → ∀ {q : ℚ}, u ≤ (q : ℝ) → q ≤ 1 →
      LiLiuCore.normWeight u ≤ (LiLiuCore.stepCapQ q : ℝ)) →
    (∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ LiLiuCore.normWeight u ∧ LiLiuCore.normWeight u ≤ 1) →
    (((13584 / 10000 : ℝ) < LiLiuCore.sigma LiLiuCore.N0 ∧
        LiLiuCore.sigma LiLiuCore.N0 < (13592 / 10000 : ℝ)) →
      (∀ {u : ℝ}, 0 < u → u ≤ 1 → ∀ {q : ℚ}, u ≤ (q : ℝ) → q ≤ 1 →
        LiLiuCore.normWeight u ≤ (LiLiuCore.stepCapQ q : ℝ)) →
      ∃ (D : ℕ) (S : LiLiuCore.HatSystem D) (W : Fin 100 → Fin D → ℝ) (η : ℝ),
        0 < η ∧
        ∀ c : Fin 100 → ℝ,
          let f : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linComb (W r) u
          let df : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linCombD (W r) u
          η * (∑ r : Fin 100, c r ^ 2) ≤
            LiLiuCore.opForm f f - (LiLiuCore.sigma LiLiuCore.N0 / 27000) * LiLiuCore.normForm f df f df) →
    ((∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ LiLiuCore.normWeight u ∧ LiLiuCore.normWeight u ≤ 1) →
      0 < LiLiuCore.sigma LiLiuCore.N0 →
      ∀ {D : ℕ} (S : LiLiuCore.HatSystem D) (W : Fin 100 → Fin D → ℝ) {η : ℝ}, 0 < η →
      (∀ c : Fin 100 → ℝ,
        let f : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linComb (W r) u
        let df : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * S.linCombD (W r) u
        η * (∑ r : Fin 100, c r ^ 2) ≤
          LiLiuCore.opForm f f - (LiLiuCore.sigma LiLiuCore.N0 / 27000) * LiLiuCore.normForm f df f df) →
      ∃ g : Fin 100 → ℝ → ℝ,
        (∀ r : Fin 100, ContDiff ℝ 6 (g r)) ∧
        (∀ r : Fin 100, Function.support (g r) ⊆ Set.Icc ((1 : ℝ) / LiLiuCore.N0) (1 - (1 : ℝ) / LiLiuCore.N0)) ∧
        ∀ c : Fin 100 → ℝ, c ≠ 0 →
          let F : ℝ → ℝ := fun u => ∑ r : Fin 100, c r * g r u
          0 < LiLiuCore.opForm F F - (LiLiuCore.sigma LiLiuCore.N0 / 27000) * LiLiuCore.normForm F (deriv F) F (deriv F)) →
    (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (T : E →L[ℂ] E) (basis : HilbertBasis ℕ ℂ E) (mu : ℕ → ℝ),
      (∀ j : ℕ, T (basis j) = (↑(mu j) : ℂ) • basis j) → Summable (fun j : ℕ => mu j ^ 2) →
      ∀ {l : ℕ} {t : ℝ}, 0 < t → ∀ (v : Fin l → E),
      (∀ a b : Fin l, (inner ℂ (v a) (v b)).im = 0) →
      (∀ a b : Fin l, (inner ℂ (v a) (T (v b))).im = 0) →
      (∀ c : Fin l → ℝ, c ≠ 0 →
        let w : E := ∑ a : Fin l, (c a : ℂ) • v a
        t * ‖w‖ ^ 2 < (inner ℂ w (T w)).re) →
      LiLiuCore.rankAtLeast mu l t) →
    ¬ (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let theta : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    let rootCount : ℕ → ℕ := fun p =>
      ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
    let f : ℝ → ℝ := fun u => rho (4 * u - 3 / 2) / Real.sqrt (mass / 4)
    let splitMass : ℕ → ℝ := fun N =>
      (∑ p ∈ (Finset.Ico 1 N).filter (fun p =>
        Nat.Coprime p N ∧ p ≠ 229 ∧ rootCount p = 3),
        f ((p : ℝ) / N) ^ 2 * theta p * theta (N - p)) / N
    ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) → localGRH N →
      ∀ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ) (T : H N →L[ℂ] H N),
        (∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
          ∀ k₀ : H N, (∀ v : H N, eval N v z = inner ℂ k₀ v) →
            eval N (T k₀) s = kernel N s z) →
        IsCompactOperator T → IsSelfAdjoint T → Summable (fun j : ℕ => mu j ^ 2) →
        (∀ j : ℕ, T (basis j) = (↑(mu j) : ℂ) • basis j) →
        (rankAtLeast mu (k N) (sigma N / (4 * Real.sqrt (U (k N)))) →
          sigma N / 12 ≤ splitMass N)) :=
 l4_rg fun hx hy hs hsg hth hwc hwb hpl hml hrk0 hC => by
 obtain ⟨hE,hL,hk,hl0,_⟩:=hwit
 have hsp:0 < sigma N0:=lt_trans (by norm_num) hsg.1
 have hG:=l4_g N0
 have ha:l4_a < l4_b:=(large_parameters hL).2.2
 have hab:(1/9:ℝ) ∈ Ioo l4_a l4_b :=
  ⟨by unfold l4_a ConditionalGoldbach.alpha;rw [div_lt_div_iff₀ (by linarith) (by norm_num)];linarith,
   by unfold l4_b ConditionalGoldbach.beta;norm_num⟩
 have h9:(0:ℝ) < 1/9:=by norm_num
 obtain ⟨D,S,W,η,hη,hco⟩:=hpl hsg hwc
 obtain ⟨g,hsm,hsp0,hgp⟩:=hml hwb hsp S W hη hco
 obtain ⟨_,_,hK,hS,_,hD,_⟩:=proposition_5_3 N0 hE hL hG ha
 let d:=Classical.choice hD
 have ⟨h0,h1,h2⟩ : (0:ℝ) < 1/N0 ∧ 1-(1:ℝ)/N0 < 1 ∧ (1:ℝ)/N0 ≤ 1-1/N0:=by norm_num [N0]
 let sg (r:Fin 100):l4_W (g r):=⟨hsm r,_,_,h0,h1,h2,hsp0 r⟩
 have hrep (f) (s:l4_W f):=testVector_rep N0 N0 l4_p f s (1/9) h9 hab
 have hcd (r):ContDiff ℝ 3 (companion (g r)):=(companion_contDiff (sg r)).of_le (by norm_num)
 have hcs (r):=companion_support_subset (sg r)
 let q (r) (τ : ℝ):=(Real.sqrt (2*Real.pi))⁻¹*mellinD (companion (g r)) (Real.exp (-τ)/N0)
 have cq (r):Continuous (q r):=Continuous.const_mul ((mellinD_contDiff_finite 2 (hcd r)).continuous.comp (by fun_prop)) _
 have qs (r):HasCompactSupport (q r):=(finite_derivativeDensity_hasCompactSupport N0 l4_p _ _ _ h0 (hcs r)).mul_left
 have hw (r):l4_t (g r) (sg r)=weightedTestVector l4_a l4_b (q r) (cq r) (qs r) :=
  ext_inner_right ℂ fun ψ => by
   change paperInner ψ _=paperInner ψ _
   rw [← hrep _ (sg r) ψ,finiteFunctionalValue_density N0 l4_p _ (hcd r) _ _ (hcs r) (1/9) h9 hab,
    weightedTestVector_pairing];dsimp [q];push_cast;rw [← integral_const_mul]
   exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
 have mL (r):=(weighted_test_memLp l4_a l4_b (q r) (cq r) (qs r)).coeFn_toLp
 have hrk:rankAtLeast d.values 100 (sigma N0/27000) :=
  hrk0 (residualOperator ha N0) d.basis d.values d.diagonal d.squareSummable
   (div_pos hsp (by norm_num)) (fun r => l4_t (g r) (sg r))
   (fun a b => by
    let w:=hardyWeight l4_a l4_b
    rw [hw a,hw b,L2.inner_def,integral_congr_ae (g:=fun τ => ((q b τ/w τ*(q a τ/w τ):ℝ):ℂ)) (by
     filter_upwards [mL a,mL b] with τ e₁ e₂
     simp only [weightedTestVector];rw [e₁,e₂]
     simp [w,RCLike.inner_apply,conj_ofReal]),
     integral_complex_ofReal,ofReal_im])
   (fun a b => by
    obtain ⟨y₁,y₂,hrp⟩:=mixed_kernel N0 N0 l4_p hE hL hG ha _ _
     (hcd a) (hcd b) h0 h0 (hcs a) (hcs b)
    obtain ⟨r₁,r₂,he⟩:=hrp (1/9) h9 hab
    rw [show y₁ = l4_t (g a) (sg a) from ext_inner_right ℂ fun ψ => (r₁ ψ).symm.trans (hrep _ (sg a) ψ),
     show y₂ = l4_t (g b) (sg b) from ext_inner_right ℂ fun ψ => (r₂ ψ).symm.trans (hrep _ (sg b) ψ)] at he
    change (paperInner _ _).im=0;rw [he];apply conj_eq_iff_im.mp
    rw [verticalMellin_conj];apply congrArg (verticalMellin (1/9));funext s
    rw [verticalMellin_conj];apply congrArg (verticalMellin (1/9));funext z
    rw [show (N0:ℂ)^(conj s+conj z)=conj ((N0:ℂ)^(s+z)) by
     rw [← map_add,← ofReal_natCast];exact ofReal_cpow_conj _ (by norm_num [N0]) _,
     real_mellin_conj,real_mellin_conj,← residual_conj]
    simp only [map_mul,conj_conj])
   fun c hc => by
    obtain ⟨v,hv_eq,hv_lt⟩:=by with_reducible exact l4_um (hgp c hc)
    let F (u:ℝ):ℝ:=∑ r,c r*g r u
    let sF:l4_W F:=⟨ContDiff.sum fun r _ => contDiff_const.mul (hsm r),_,_,h0,h1,h2,
     fun u hu => by
      by_contra ho;exact hu (Finset.sum_eq_zero fun r _ =>
       mul_eq_zero_of_right _ (by_contra fun h => ho (hsp0 r h)))⟩
    have htv:(∑ r,(c r:ℂ) • l4_t (g r) (sg r))=l4_t F sF:=by
     symm;apply ext_inner_right ℂ;intro ψ;rw [sum_inner];change paperInner ψ _=_
     rw [← hrep F sF ψ]
     simp_rw [inner_smul_left,conj_ofReal,show ∀ r,
      inner ℂ (l4_t (g r) (sg r)) ψ = _ from fun r => (hrep _ (sg r) ψ).symm]
     let M (φ : ℝ → ℝ):=mellin fun u => (companion φ u:ℂ)
     have hm (z):M F z = ∑ r,(c r:ℂ)*M (g r) z:=by
      dsimp only [M];unfold mellin
      trans ∫ u in Ioi (0:ℝ),∑ r,(c r:ℂ)*((u:ℂ)^(z-1) • (companion (g r) u:ℂ))
      · refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
        unfold companion;dsimp only [F];push_cast
        simp only [smul_eq_mul,Finset.mul_sum];exact Finset.sum_congr rfl fun _ _ => by ring
      · rw [integral_finsetSum _ fun r _ => (mellinWeight_convergent (sg r) z).const_mul _]
        exact Finset.sum_congr rfl fun r _ => integral_const_mul _ _
     let L:=line (1/9)
     let K (φ : ℝ → ℝ) (t):=(N0:ℂ)^L t*M φ (L t)*(1+L t)*fourierLaplace ψ (L t)
     unfold finiteFunctionalValue verticalMellin
     change _*(∫ t,K F t) = ∑ r,(c r:ℂ)*(_*∫ t,K (g r) t)
     rw [show (fun t => K F t)=fun t => ∑ r,(c r:ℂ)*K (g r) t by
      funext t;dsimp only [K];rw [hm];simp only [Finset.mul_sum,Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring,
      integral_finsetSum _ fun r _ => (finiteFunctionalValue_integrable N0 l4_p
       _ (hcd r) _ _ (hcs r) (1/9) h9 hab ψ).const_mul _,Finset.mul_sum]
     exact Finset.sum_congr rfl fun r _ => by rw [integral_const_mul];ring
    have hq:=multiple_quadratic 1 (by decide) N0 hE hL hG ha F sF (1/9) h9 hab le_rfl
    change ‖l4_t F sF‖^2=normFunctional (1*N0) F l4_a ∧
     paperInner (residualOperator ha N0 (l4_t F sF)) (l4_t F sF)=_ at hq
    simp only [one_mul] at hq
    have hI {p:ℝ → ℝ} (hp:∀ u:ℝ,1 ≤ u → p u=0):∫ u in Ioi (0:ℝ),p u = ∫ u in Ioo 0 1,p u :=
     setIntegral_eq_of_subset_of_ae_sdiff_eq_zero measurableSet_Ioi.nullMeasurableSet
      Ioo_subset_Ioi_self (Eventually.of_forall fun u hu => hp u (le_of_not_gt fun h => hu.2 ⟨hu.1,h⟩))
    have hnm:‖l4_t F sF‖^2=normForm F (deriv F) F (deriv F):=by
     rw [hq.1];unfold normFunctional normForm
     rw [hI fun u hu1 => by
      have hev:companion F =ᶠ[nhds u] 0:=by
       filter_upwards [Ioi_mem_nhds (lt_of_lt_of_le sF.upper_lt_one hu1)] with v hv
       simp [companion,show F v=0 by by_contra h;exact (not_lt_of_ge (sF.mem_support_interval h).2) hv]
      simp [derivativeWeight,hev.self_of_nhds,hev.deriv_eq],← integral_const_mul]
     refine setIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
     have hup:=hu.1;have sq:=Real.sq_sqrt hup.le
     rw [show derivativeWeight F u=Real.sqrt u*(F u/2 - u*deriv F u) by
      have de:=(Real.hasDerivAt_sqrt hup.ne').mul ((sF.smooth.differentiable (by norm_num)) u).hasDerivAt
      unfold derivativeWeight companion
      rw [show deriv (fun v => Real.sqrt v*F v) u=1/(2*Real.sqrt u)*F u+Real.sqrt u*deriv F u from de.deriv]
      field_simp;rw [sq];ring,mul_pow,sq]
     unfold normWeight l4_a ConditionalGoldbach.alpha ConditionalGoldbach.beta LiLiuCore.alpha LiLiuCore.beta
     have hden:1+Real.rpow (N0*u) (-2*(1/8 - 1/Real.log N0)) ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg one_pos (Real.rpow_nonneg (by positivity) _))
     field_simp [hup.ne',(by positivity:(2*Real.pi:ℝ) ≠ 0),hden]
    have hre:(inner ℂ (l4_t F sF) (residualOperator ha N0 (l4_t F sF))).re=opForm F F:=by
     change (paperInner _ _).re=_;rw [hq.2,l4_d N0 hE (by decide) F sF]
     have hd0 (j:ℕ):differenceConvolution F (j+1:ℝ)=0:=by
      by_contra h;linarith [(differenceConvolution_support F sF h).2,
       sF.lower_pos,sF.upper_lt_one,j.cast_nonneg (α:=ℝ)]
     rw [tsum_eq_single 0]
     · simp only [Nat.zero_add,one_mul,Nat.cast_one,div_one,original_series]
       change (_ - (sigma N0:ℂ)*_).re=_
       have hs1:signedConvolution F 1 = -(∫ u in Ioo (0:ℝ) 1,F u*F (1-u)):=by
        unfold signedConvolution sumConvolution
        rw [show differenceConvolution F 1=0 by simpa using hd0 0,mul_zero,zero_sub,neg_inj]
        exact hI fun u hu1 => by
         rw [show F u=0 by by_contra h;exact not_lt_of_ge hu1 (sF.mem_support_unit h).2,zero_mul]
       rw [hs1];unfold opForm l4_v;simp;ring
     · intro j hj;simp only [Nat.cast_add,Nat.cast_one,div_one]
       have hs0:sumConvolution F (j+1:ℝ)=0:=by
        by_contra h;have:(1:ℝ) ≤ j:=by exact_mod_cast Nat.pos_of_ne_zero hj
        linarith [(sumConvolution_support F sF h).2,sF.upper_lt_one]
       rw [show signedConvolution F ((j:ℝ)+1)=0 by unfold signedConvolution;rw [hd0 j,hs0];ring,
        ofReal_zero,mul_zero]
    dsimp only [F] at htv hnm hre;dsimp only;rw [htv,hnm]
    exact lt_of_lt_of_eq hv_lt (hv_eq.trans hre.symm)
 have hle:=hC N0 hE hL hG d.basis d.values (residualOperator ha N0)
  (fun s z hs0 hz0 k₀ hk₀ => by
   classical
   dsimp only at hs0 hz0 hk₀ ⊢
   have hs' : s ∈ strip l4_a l4_b:=hs0
   have hz' : z ∈ strip l4_a l4_b:=hz0
   rw [show k₀ = evaluationVector z from ext_inner_right ℂ fun w => (hk₀ w).symm.trans (evaluationVector_spec hz' w)]
   have hp:=proposition_5_4_kernel_pairing N0 hE hL hG ha s z hs' hz'
   rw [← evaluationVector_spec hs',weightedKernel,ConditionalGoldbach.residual,
    characterKernel,continuedModel,original_series,starRingEnd_self_apply,
    sub_sub (1:ℂ) s (starRingEnd ℂ z)] at hp
   exact hp.symm)
  hK hS d.squareSummable d.diagonal
  (by
   dsimp only;rw [show max 1 ⌊Real.log (N0:ℝ) ^ 2⌋₊ = 100 from hk]
   obtain ⟨ix,hi,hg⟩:=hrk
   refine ⟨ix,hi,fun i => lt_of_eq_of_lt ?_ (lt_trans hth (hg i))⟩
   unfold sigma twin U energy mass rho;congr!)
 exact not_lt_of_ge (l4_lc
  (hy.trans (by dsimp only;unfold sigma twin;congr!))
  (hx.trans (by dsimp only;unfold splitMass fBump mass rho theta rootCount;congr!)) hle) hs
end LiLiuTrack4

theorem Conjectures.Cuts.Refute74e1b154388928572ec37f0b : ¬ (by
  classical
  exact
    let alpha : ℕ → ℝ := fun N => 1 / Real.log N
    let beta : ℝ := 1 / 8
    let strip : ℕ → Set ℂ := fun N => {s | alpha N < s.re ∧ s.re < beta}
    let hardyWeight : ℕ → ℝ → ℝ := fun N τ =>
      Real.exp (2 * alpha N * τ) + Real.exp (2 * beta * τ)
    let measure : ℕ → MeasureTheory.Measure ℝ := fun N =>
      MeasureTheory.Measure.withDensity MeasureTheory.volume
        (fun τ => ENNReal.ofReal (hardyWeight N τ))
    let H : ℕ → Type := fun N => MeasureTheory.Lp ℂ 2 (measure N)
    let evalIntegrand : (N : ℕ) → H N → ℂ → ℝ → ℂ :=
      fun N v s τ => v τ * Complex.exp (s * τ)
    let eval : (N : ℕ) → H N → ℂ → ℂ := fun N v s =>
      (↑(Real.sqrt (2 * Real.pi)) : ℂ)⁻¹ * ∫ τ : ℝ, evalIntegrand N v s τ
    let twin : ℕ → ℝ := fun p =>
      if p.Prime ∧ 2 < p then 1 - 1 / ((p : ℝ) - 1) ^ 2 else 1
    let sigma : ℕ → ℝ := fun N => 2 * (∏' p : ℕ, twin p) *
      ∏ p ∈ N.primeFactors.filter (2 < ·), (((p : ℝ) - 1) / ((p : ℝ) - 2))
    let localGRH : ℕ → Prop := fun N =>
      ∀ (d : ℕ) (_ : NeZero d), d ∣ N → ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
        ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2
    let diagonal : ℕ → ℂ → ℕ → ℂ := fun N w n =>
      if 0 < n ∧ Nat.Coprime n N then
        (↑(ArithmeticFunction.vonMangoldt n) : ℂ) ^ 2 / (n : ℂ) ^ (1 + w) else 0
    let euler : ℕ → ℂ → ℕ → ℂ := fun N w p =>
      if p.Prime ∧ 2 < p ∧ ¬ p ∣ N then 1 + (p : ℂ) ^ (-w) / ((p : ℂ) - 2) else 1
    let gammaRatio : ℂ → ℂ := fun s =>
      Complex.Gamma ((3 / 2 - s) / 2) / Complex.Gamma ((3 / 2 + s) / 2)
    let logDeriv : (N : ℕ) → [NeZero N] → DirichletCharacter ℂ N → ℂ → ℂ :=
      fun _ _ χ s => deriv χ.LFunction (1 / 2 + s) / χ.LFunction (1 / 2 + s)
    let kernel : (N : ℕ) → [NeZero N] → ℂ → ℂ → ℂ := fun N _ s z =>
      let w := s + star z
      let P := (2 / (N.totient : ℂ)) *
        ∑ χ ∈ Finset.univ.filter (fun χ : DirichletCharacter ℂ N => χ (-1) = -1),
          logDeriv N χ s * star (logDeriv N χ z)
      let M := (↑(sigma N) : ℂ) * ((Real.pi : ℂ) / N) ^ w *
        (∏' p : ℕ, euler N w p) * riemannZeta (1 - w) * gammaRatio s * gammaRatio (star z)
      (P - (∑' n : ℕ, diagonal N w n) - M) / ((1 + s) * (1 + star z))
    let rho : ℝ → ℝ := fun u =>
      if 0 < u ∧ u < 1 then Real.exp (-1 / (u * (1 - u))) else 0
    let theta : ℕ → ℝ := fun p => if p.Prime then Real.log p else 0
    let k : ℕ → ℕ := fun N => max 1 ⌊(Real.log N) ^ 2⌋₊
    let mass : ℝ := ∫ u : ℝ, rho u ^ 2
    let energy : ℝ := ∫ u : ℝ, deriv rho u ^ 2
    let U : ℕ → ℝ := fun l =>
      Real.exp 2 / (2 * Real.pi) * (1 + 256 * (l : ℝ) ^ 2 * energy / mass)
    let rankAtLeast : (ℕ → ℝ) → ℕ → ℝ → Prop := fun mu l t =>
      ∃ ix : Fin l → ℕ, Function.Injective ix ∧ ∀ i, t < mu (ix i)
    let rootCount : ℕ → ℕ := fun p =>
      ((Finset.range p).filter (fun a => (a ^ 3 + 1) % p = (4 * a) % p)).card
    let f : ℝ → ℝ := fun u => rho (4 * u - 3 / 2) / Real.sqrt (mass / 4)
    let splitMass : ℕ → ℝ := fun N =>
      (∑ p ∈ (Finset.Ico 1 N).filter (fun p =>
        Nat.Coprime p N ∧ p ≠ 229 ∧ rootCount p = 3),
        f ((p : ℝ) / N) ^ 2 * theta p * theta (N - p)) / N
    ∀ (N : ℕ) [NeZero N], Even N → Real.exp 10 < (N : ℝ) → localGRH N →
      ∀ (basis : HilbertBasis ℕ ℂ (H N)) (mu : ℕ → ℝ) (T : H N →L[ℂ] H N),
        (∀ s z : ℂ, s ∈ strip N → z ∈ strip N →
          ∀ k₀ : H N, (∀ v : H N, eval N v z = inner ℂ k₀ v) →
            eval N (T k₀) s = kernel N s z) →
        IsCompactOperator T → IsSelfAdjoint T → Summable (fun j : ℕ => mu j ^ 2) →
        (∀ j : ℕ, T (basis j) = (↑(mu j) : ℂ) • basis j) →
        (rankAtLeast mu (k N) (sigma N / (4 * Real.sqrt (U (k N)))) →
          sigma N / 12 ≤ splitMass N)) := by
  with_reducible exact (
    LiLiuTrack4.refutation_main
      LiLiuTrack1.witness_basic
      LiLiuTrack1.splitMass_lt_sigma_div_12
      LiLiuTrack1.sigma_bounds
      LiLiuTrack1.threshold_lt_inv_27000
      LiLiuTrack1.normWeight_le_stepCap
      LiLiuTrack1.normWeight_nonneg_and_bounded
      LiLiuTrack2.exists_100_positive_pl_directions
      LiLiuTrack3.mollify_100_positive_smooth_directions
      LiLiuTrack3.rankAtLeast_of_real_positive_subspace
  )

