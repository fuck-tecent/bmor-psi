import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.RiemannZeta
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.Analysis.Analytic.Order
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
open MeasureTheory Finset
noncomputable section

private def snNice (f : ℝ → ℂ) : Prop :=
  Measurable f ∧ ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C

private lemma snConst (z : ℂ) : snNice (fun _ => z) :=
  ⟨measurable_const,‖z‖,fun _ => le_rfl⟩

private lemma snAdd {f g : ℝ → ℂ} (h : snNice f) (k : snNice g) :
    snNice (fun c => f c + g c) := by
  obtain ⟨hf,A,ha⟩ := h
  obtain ⟨hg,B,hb⟩ := k
  exact ⟨hf.add hg,A+B,fun x => (norm_add_le _ _).trans (add_le_add (ha x) (hb x))⟩

private lemma snMul {f g : ℝ → ℂ} (h : snNice f) (k : snNice g) :
    snNice (fun c => f c * g c) := by
  obtain ⟨hf,A,ha⟩ := h
  obtain ⟨hg,B,hb⟩ := k
  refine ⟨hf.mul hg,A*B,fun x => ?_⟩
  rw [norm_mul]
  exact mul_le_mul (ha x) (hb x) (norm_nonneg _) ((norm_nonneg _).trans (ha x))

private lemma snSub {f g : ℝ → ℂ} (h : snNice f) (k : snNice g) :
    snNice (fun c => f c - g c) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using snAdd h (snMul (snConst (-1)) k)

private lemma snSum {ι : Type} (I : Finset ι) {f : ℝ → ι → ℂ}
    (h : ∀ i, snNice (fun c => f c i)) : snNice (fun c => ∑ i ∈ I, f c i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp only [sum_empty]; exact snConst _
  | @insert i s hi ih => simp only [sum_insert hi]; exact snAdd (h i) ih

private lemma snShift {f : ℝ → ℂ} (hf : snNice f) (a : ℝ) :
    snNice (fun c => f (c+a)) := by
  obtain ⟨hm,A,h⟩ := hf
  exact ⟨hm.comp (measurable_id.add measurable_const),A,fun x => h _⟩

private def snE (c : ℝ) := Complex.exp (Complex.I * ((-4*Real.pi*c:ℝ):ℂ))
private def snH (f : ℝ → ℂ) := ∫ c in Set.Icc (0:ℝ) 1, f c * snE c

private lemma snInt {f : ℝ → ℂ} (hf : snNice f) :
    IntegrableOn (fun c => f c * snE c) (Set.Icc (0:ℝ) 1) := by
  obtain ⟨hm,A,h⟩ := hf
  have he : Measurable snE := by unfold snE; fun_prop
  apply Integrable.mono' (integrableOn_const (C := A) measure_Icc_lt_top.ne)
    (hm.mul he).aestronglyMeasurable
  filter_upwards with c
  change ‖f c * snE c‖ ≤ A
  simpa [snE,norm_mul,Complex.norm_exp] using h c

private lemma snHadd {f g : ℝ → ℂ} (hf : snNice f) (hg : snNice g) :
    snH (fun c => f c + g c) = snH f + snH g := by
  simp only [snH,add_mul]
  exact integral_add (snInt hf) (snInt hg)

private lemma snHmul (a : ℂ) (f : ℝ → ℂ) :
    snH (fun c => a * f c) = a * snH f := by
  simp only [snH,mul_assoc,integral_const_mul]

private lemma snHsum (s : Finset ℕ) {f : ℝ → ℕ → ℂ} (hf : ∀ i, snNice (fun c => f c i)) :
    snH (fun c => ∑ i ∈ s, f c i) = ∑ i ∈ s, snH (fun c => f c i) := by
  simp only [snH,sum_mul]
  exact integral_finsetSum s (f := fun i c => f c i * snE c) (fun i _ => snInt (hf i))

private lemma snEshift (c : ℝ) : snE (c+1/2) = snE c := by
  have he : Complex.I * ((-4*Real.pi*(c+1/2):ℝ):ℂ) =
      Complex.I * ((-4*Real.pi*c:ℝ):ℂ) + (-1:ℤ) * (2*(Real.pi:ℂ)*Complex.I) := by
    push_cast
    ring
  unfold snE
  rw [he,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

private lemma snHshift {f : ℝ → ℂ} (hf : Function.Periodic f 1) :
    snH (fun c => f (c+1/2)) = snH f := by
  let g := fun c => f c * snE c
  have hg : Function.Periodic g 1 := by
    intro c
    unfold g
    rw [hf c,show c+1 = c+1/2+1/2 by ring,snEshift,snEshift]
  have he : (fun c => f (c+1/2)*snE c) = fun c => g (c+1/2) := by
    ext1 c
    simp only [g,snEshift]
  unfold snH
  rw [he,integral_Icc_eq_integral_Ioc,integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_add_right]
  simpa only [zero_add,add_comm (1:ℝ) (1/2)] using hg.intervalIntegral_add_eq (1/2) 0

private def snB (N : ℕ) (I : Finset ℕ) (l f g : ℕ → ℂ) : ℂ :=
  ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then (l n*l m)*f n*g m else 0

private lemma snBsym (N : ℕ) (I : Finset ℕ) (l f g : ℕ → ℂ) :
    snB N I l f g = snB N I l g f := by
  unfold snB
  rw [sum_comm]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  rw [Nat.add_comm m n]
  split <;> ring

private lemma snBnice (N : ℕ) (I : Finset ℕ) (l : ℕ → ℂ) {f g : ℝ → ℕ → ℂ}
    (hf : ∀ n, snNice (fun c => f c n)) (hg : ∀ n, snNice (fun c => g c n)) :
    snNice (fun c => snB N I l (f c) (g c)) := by
  unfold snB
  apply snSum
  intro n
  apply snSum
  intro m
  by_cases h : n+m ≤ N
  · simp only [h,ite_true]
    exact snMul (snMul (snConst _) (hf n)) (hg m)
  · simp only [h,ite_false]
    exact snConst _

private lemma snBlinear (N : ℕ) (I : Finset ℕ) (l f g h : ℕ → ℂ) (a : ℂ) :
    snB N I l (fun n => f n + a*g n) h = snB N I l f h + a*snB N I l g h := by
  simp only [snB,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  split <;> ring

private lemma snBexpand (N : ℕ) (I : Finset ℕ) (l f g : ℕ → ℂ) (a : ℂ) :
    snB N I l (fun n => f n+a*g n) (fun n => f n+a*g n) =
      snB N I l f f + 2*a*snB N I l f g + a^2*snB N I l g g := by
  rw [snBlinear,snBsym N I l f,snBlinear,snBsym N I l g (fun n => _ + _),
    snBlinear, snBsym N I l g f]
  ring

private lemma snBsum (N : ℕ) (I : Finset ℕ) (l : ℕ → ℂ) (p : ℕ → ℕ → ℂ)
    (σ : ℕ → ℂ) (hσ : ∀ i, σ i ^ 2 = 1) (W : ℕ) :
    let u := fun n => ∑ i ∈ range W, σ i * p i n
    snB N I l u u = (∑ i ∈ range W, snB N I l (p i) (p i)) +
      ∑ j ∈ range W, ∑ i ∈ range j, σ i * σ j * (2 * snB N I l (p i) (p j)) := by
  dsimp only
  induction W with
  | zero => simp [snB]
  | succ W ih =>
    rw [sum_range_succ (fun i => snB N I l (p i) (p i)),sum_range_succ (fun j =>
      ∑ i ∈ range j, σ i * σ j * (2 * snB N I l (p i) (p j)))]
    have he : (fun n => ∑ i ∈ range (W+1), σ i * p i n) =
        fun n => (∑ i ∈ range W, σ i * p i n) + σ W*p W n := by
      ext1 n
      rw [sum_range_succ]
    rw [he,snBexpand,hσ,ih]
    have eq : snB N I l (fun n => ∑ i ∈ range W, σ i * p i n) (p W) =
        ∑ i ∈ range W, σ i * snB N I l (p i) (p W) := by
      generalize p W = q
      clear ih he
      induction W with
      | zero => simp [snB]
      | succ W h =>
        simp only [sum_range_succ]
        rw [snBlinear,h]
    rw [eq,mul_sum]
    have e : (∑ i ∈ range W, 2*σ W*(σ i*snB N I l (p i) (p W))) =
        ∑ i ∈ range W, σ i * σ W * (2 * snB N I l (p i) (p W)) := by
      exact sum_congr rfl fun _ _ => by ring
    rw [e]
    ring

private def snT (N : ℕ) (f g : ℕ → ℂ) :=
  ∑ n ∈ Icc 1 N, ∑ m ∈ Icc 1 (N-n), f n * g m

private lemma snTrect (N : ℕ) (f g : ℕ → ℂ) :
    snT N f g = snB N (Icc 1 N) (fun _ => 1) f g := by
  unfold snT snB
  refine sum_congr rfl fun n hn => ?_
  simp only [one_mul, ← sum_filter]
  have h : (Icc 1 N).filter (fun m => n+m ≤ N) = Icc 1 (N-n) := by
    ext m
    simp only [mem_filter,mem_Icc]
    omega
  rw [h]

private lemma snTsym (N : ℕ) (f g : ℕ → ℂ) : snT N f g = snT N g f := by
  rw [snTrect,snTrect,snBsym]

private lemma snTnice (N : ℕ) {f g : ℝ → ℕ → ℂ}
    (hf : ∀ n, snNice (fun c => f c n)) (hg : ∀ n, snNice (fun c => g c n)) :
    snNice (fun c => snT N (f c) (g c)) := by
  simp only [snTrect]
  exact snBnice _ _ _ hf hg

private def snW (a : ℝ) (l u : ℕ → ℂ) (n : ℕ) :=
  if a ≤ (n:ℝ) then l n * u n else 0

private def snX (N : ℕ) (a : ℝ) (l u : ℕ → ℂ) : ℂ :=
  ∑ n ∈ Icc 1 N, if a ≤ (n:ℝ) then l n * u n *
    ∑ m ∈ Icc 1 (N-n), (l m-1) else 0

private lemma snWX (N : ℕ) (a : ℝ) (l u : ℕ → ℂ) :
    snT N (snW a l u) (fun n => l n - 1) = snX N a l u := by
  unfold snT snX snW
  refine sum_congr rfl fun n hn => ?_
  rw [← mul_sum]
  split <;> simp

private lemma snWW (N : ℕ) (a b : ℝ) (hab : a + b = (N:ℝ))
    (l u v : ℕ → ℂ) :
    snT N (snW a l u) (snW a l v) =
    snB N ((Icc 1 N).filter (fun n : ℕ => a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b)) l u v := by
  rw [snTrect]
  unfold snB snW
  simp only [one_mul,sum_filter]
  refine sum_congr rfl fun n hn => ?_
  rw [Finset.ite_sum_zero]
  refine sum_congr rfl fun m hm => ?_
  by_cases h : n+m ≤ N
  · have ht : (n:ℝ) + (m:ℝ) ≤ (N:ℝ) := by exact_mod_cast h
    split_ifs <;> first | ring1 | grind
  · simp [h]

private def snR (N : ℕ) (a : ℝ) (l u : ℕ → ℂ) :=
  let F := fun n => l n * (1 + if a ≤ (n:ℝ) then u n else 0) - 1
  snT N F F - snT N (fun n => l n-1) (fun n => l n-1)

private lemma snRnice (N : ℕ) (a : ℝ) (l : ℕ → ℂ) {u : ℝ → ℕ → ℂ}
    (hu : ∀ n, snNice (fun c => u c n)) :
    snNice (fun c => snR N a l (u c)) := by
  let F := fun c (n : ℕ) => l n * (1 + if a ≤ (n:ℝ) then u c n else 0) - 1
  have h (n : ℕ) : snNice (fun c => F c n) := by
    unfold F
    split_ifs
    · exact snSub (snMul (snConst _) (snAdd (snConst _) (hu n))) (snConst _)
    · exact snConst _
  exact snSub (snTnice N (f := F) (g := F) h h) (snConst _)

private lemma snRavg (N : ℕ) (a b : ℝ) (hab : a+b = (N:ℝ)) (l u v : ℕ → ℂ) :
    let I := (Icc 1 N).filter (fun n : ℕ => a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b)
    snR N a l (fun n => u n + v n) + snR N a l (fun n => u n - v n) =
      2*(2*snX N a l u + (snB N I l u u + snB N I l v v)) := by
  dsimp only
  rw [← snWX,← snWW N a b hab,← snWW N a b hab]
  let F := fun n => l n - 1
  have h := snTsym N F (snW a l u)
  rw [show (2:ℂ)*(2*snT N (snW a l u) F +
    (snT N (snW a l u) (snW a l u) + snT N (snW a l v) (snW a l v))) =
    2*(snT N (snW a l u) F + snT N F (snW a l u) +
    (snT N (snW a l u) (snW a l u) + snT N (snW a l v) (snW a l v))) by rw [h]; ring]
  unfold F snR snT snW
  simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_congr rfl fun n _ => sum_congr rfl fun m _ => ?_
  split_ifs <;> ring

private lemma snXnice (N : ℕ) (a : ℝ) (l : ℕ → ℂ) {u : ℝ → ℕ → ℂ}
    (hu : ∀ n, snNice (fun c => u c n)) :
    snNice (fun c => snX N a l (u c)) := by
  unfold snX
  apply snSum
  intro n
  split_ifs
  · exact snMul (snMul (snConst _) (hu n)) (snConst _)
  · exact snConst _

private lemma snAvg {F X Q : ℝ → ℂ} {Y : ℝ → ℕ → ℕ → ℂ} (W : ℕ)
    (hf : snNice F) (hp : Function.Periodic F 1) (hx : snNice X) (hq : snNice Q)
    (hy : ∀ i j, snNice (fun c => Y c i j))
    (he : ∀ c, F c + F (c+1/2) =
      2*(2*X c + Q c + ∑ j ∈ range W, ∑ i ∈ range j, Y c i j)) :
    snH F = 2*snH X + snH Q + ∑ j ∈ range W, ∑ i ∈ range j, snH (fun c => Y c i j) := by
  have h := congrArg snH (funext he)
  have hz (j : ℕ) : snNice (fun c => ∑ i ∈ range j, Y c i j) :=
    snSum _ (fun i => hy i j)
  rw [snHadd hf (snShift hf _),snHshift hp,snHmul,
    snHadd (snAdd (snMul (snConst 2) hx) hq) (snSum (range W) hz),
    snHadd (snMul (snConst 2) hx) hq,snHmul,snHsum _ hz] at h
  have e (j : ℕ) : snH (fun c => ∑ i ∈ range j, Y c i j) =
      ∑ i ∈ range j, snH (fun c => Y c i j) := snHsum _ (fun i => hy i j)
  simp_rw [e] at h
  rw [← two_mul] at h
  exact mul_left_cancel₀ (by norm_num : (2:ℂ) ≠ 0) h

private def snP (d : ℕ → ℝ → ℕ → ℂ) (k i : ℕ) (c : ℝ) (n : ℕ) :=
  (d i c n + (if k = 0 then 1 else -1)*d i (c+1/2) n)/2

private lemma snPair (d : ℕ → ℝ → ℕ → ℂ) (hd : ∀ i n, Function.Periodic (fun c => d i c n) 1)
    (σ : ℕ → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i : ℕ) (c : ℝ) (n : ℕ) :
    d i (c+(1-σ i)/4) n = snP d 0 i c n + (σ i:ℂ)*snP d 1 i c n ∧
    d i (c+1/2+(1-σ i)/4) n = snP d 0 i c n - (σ i:ℂ)*snP d 1 i c n := by
  have e : d i (c+1) n = d i c n := hd i n c
  rcases hσ i with h|h
  · simp [h,snP]
    constructor <;> ring
  · rw [h,show c+(1-(-1:ℝ))/4 = c+1/2 by ring,
      show c+1/2+(1-(-1:ℝ))/4 = c+1 by ring,e]
    simp [snP]
    constructor <;> ring

set_option maxHeartbeats 1500000 in
private lemma snIdentity (N W : ℕ) (a b : ℝ) (hab : a+b = (N:ℝ))
    (l : ℕ → ℂ) (d : ℕ → ℝ → ℕ → ℂ)
    (hd : ∀ i n, Function.Periodic (fun c => d i c n) 1)
    (hm : ∀ i n, snNice (fun c => d i c n))
    (σ : ℕ → ℝ) (hσ : ∀ i, σ i = 1 ∨ σ i = -1) :
    let I := (Icc 1 N).filter (fun n : ℕ => a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b)
    let U := fun c n => ∑ i ∈ range W, snP d 0 i c n
    let p := snP d 1
    let R := fun (c : ℝ) n => ∑ i ∈ range W, d i (c+(1-σ i)/4) n
    snH (fun c => snR N a l (R c)) = 2 * snH (fun c => snX N a l (U c)) +
      snH (fun c => snB N I l (U c) (U c) + ∑ i ∈ range W, snB N I l (p i c) (p i c)) +
      ∑ j ∈ range W, ∑ i ∈ range j, (σ i:ℂ)*(σ j:ℂ)*
        (2 * snH (fun c => snB N I l (p i c) (p j c))) := by
  intro I U p R
  let F := fun c => snR N a l (R c)
  let X := fun c => snX N a l (U c)
  let Q := fun c => snB N I l (U c) (U c) + ∑ i ∈ range W, snB N I l (p i c) (p i c)
  let Y := fun c i j => (σ i:ℂ)*(σ j:ℂ)*(2*snB N I l (p i c) (p j c))
  have hf : snNice F := by
    apply snRnice (u := R)
    intro n
    exact snSum _ (f := fun c i => d i (c+(1-σ i)/4) n)
      (fun i => snShift (hm i n) _)
  have hp : Function.Periodic F 1 := by
    intro c
    have he : R (c+1) = R c := by
      funext n
      apply sum_congr rfl
      intro i _
      rw [add_right_comm]
      exact hd i n _
    unfold F
    rw [he]
  have hP (k i n : ℕ) : snNice (fun c => snP d k i c n) := by
    simp only [snP,div_eq_mul_inv]
    exact snMul (snAdd (hm i n) (snMul (snConst _) (snShift (hm i n) _))) (snConst _)
  have hU (n : ℕ) : snNice (fun c => U c n) :=
    snSum _ (f := fun c i => snP d 0 i c n) (fun i => hP 0 i n)
  have hb (i j : ℕ) : snNice (fun c => snB N I l (p i c) (p j c)) :=
    snBnice _ _ _ (f := p i) (g := p j) (hP 1 i) (hP 1 j)
  have hx : snNice X := snXnice _ _ _ (u := U) hU
  have hq : snNice Q := snAdd (snBnice _ _ _ (f := U) (g := U) hU hU)
    (snSum _ (f := fun c i => snB N I l (p i c) (p i c)) (fun i => hb i i))
  have hy (i j : ℕ) : snNice (fun c => Y c i j) :=
    snMul (snConst _) (snMul (snConst 2) (hb i j))
  have he (c : ℝ) : F c + F (c+1/2) =
      2*(2*X c + Q c + ∑ j ∈ range W, ∑ i ∈ range j, Y c i j) := by
    let v := fun n => ∑ i ∈ range W, (σ i:ℂ)*p i c n
    have h₁ : R c = fun n => U c n + v n := by
      funext n
      unfold R U v
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => (snPair d hd σ hσ i c n).1
    have h₂ : R (c+1/2) = fun n => U c n - v n := by
      funext n
      unfold R U v
      rw [← sum_sub_distrib]
      exact sum_congr rfl fun i _ => (snPair d hd σ hσ i c n).2
    have hσ' (i : ℕ) : (σ i:ℂ)^2 = 1 := by rcases hσ i with e|e <;> simp [e]
    have hB := snBsum N I l (fun i => p i c) (fun i => (σ i:ℂ)) hσ' W
    change snB N I l v v = _ at hB
    unfold F X Q Y
    rw [h₁,h₂,snRavg N a b hab]
    rw [show snB N ((Icc 1 N).filter (fun n : ℕ => a ≤ (n:ℝ) ∧ (n:ℝ) ≤ b)) l v v = _ from hB]
    simp only [add_assoc,I]
  refine (snAvg (Y := Y) W hf hp hx hq hy he).trans ?_
  unfold X Q Y
  simp only [snHmul]

private lemma snCos (f : ℝ → ℝ) (h : Measurable f) :
    snNice (fun c => (Real.cos (f c) : ℂ)) := by
  refine ⟨Complex.measurable_ofReal.comp (Real.measurable_cos.comp h),1,fun c => ?_⟩
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact Real.abs_cos_le_one _

private lemma snTerm (s : ℝ → ℝ) (hs : Measurable s) (a b y v : ℝ) :
    snNice (fun c => ((a * (Real.cos (s c*v)-Real.cos (y*v)) +
      b*(1-Real.cos ((s c-y)*v)):ℝ):ℂ)) := by
  simp only [Complex.ofReal_add,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_one]
  exact snAdd (snMul (snConst _) (snSub
    (snCos (fun c => s c*v) (hs.mul measurable_const)) (snConst _)))
    (snMul (snConst _) (snSub (snConst _)
      (snCos (fun c => (s c-y)*v) ((hs.sub measurable_const).mul measurable_const))))

private lemma snRound (δ y c : ℝ) :
    δ*((⌊y/δ-(c+1)+1/2⌋:ℤ)+(c+1)) = δ*((⌊y/δ-c+1/2⌋:ℤ)+c) := by
  rw [show y/δ-(c+1)+1/2 = y/δ-c+1/2-1 by ring,Int.floor_sub_one]
  push_cast
  ring

set_option maxHeartbeats 1500000 in
theorem Conjectures.TriangleLogSaving.SN2 : (RiemannHypothesis →
∀ N : ℕ, 100 ≤ N →
let mult : ℝ → ℕ := fun y => analyticOrderNatAt riemannZeta ((1/2:ℂ) + (y:ℂ)*Complex.I)
let X := (N:ℝ)/2
let L := Real.log X
let η := (N:ℝ)^(-1/10:ℝ)
let A := (N:ℝ)^(1/4:ℝ)
let cap := ⌊Real.sqrt (X*(1-η))/4⌋₊
∀ (W : ℕ) (t : ℕ → ℝ) (Γ : Finset ℝ), 0 < W → t 0 = A →
let B := t W
(∀ i < W, t i < t (i+1) ∧ t (i+1) = min B (t i + Real.log N^2*Real.sqrt (t i))) →
(∀ y : ℝ, y ∈ Γ ↔ A < y ∧ y ≤ B ∧ 0 < mult y) → B ∈ Γ →
let M := ∑ y ∈ Γ, mult y
M ≤ cap → (∀ y : ℝ, B < y → 0 < mult y →
  (∀ z : ℝ, B < z → z < y → mult z = 0) → cap < M+mult y) →
let J : ℕ → Finset ℝ := fun i => Γ.filter (fun y => t i < y ∧ y ≤ t (i+1))
let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * (x : ℂ))
let δ := 2*Real.pi/L
let s : ℝ → ℝ → ℝ := fun y c => δ*((⌊y/δ-c+1/2⌋:ℤ)+c)
let d : ℕ → ℕ → ℝ → ℕ → ℂ := fun r i c n =>
  ∑ y ∈ J i, let m := (mult y:ℝ)
             let v := Real.log n
             let u := s y c
             let b := 2*m^2/(n:ℝ)*(1-Real.cos ((u-y)*v))
             ((-2*m/Real.sqrt n*(Real.cos (u*v)-Real.cos (y*v)) + (if r = 1 then b else 0):ℝ):ℂ)
let P : ℕ → ℕ → ℕ → ℝ → ℕ → ℂ := fun r k i c n =>
  (d r i c n + (if k = 0 then 1 else -1)*d r i (c+1/2) n)/2
let V : ℕ → ℕ → ℝ → ℕ → ℂ := fun r k c n => ∑ i ∈ Finset.range W, P r k i c n
let H : (ℝ → ℂ) → ℂ := fun f => ∫ c in Set.Icc (0:ℝ) 1, f c*e (-4*Real.pi*c)
let Λ : ℕ → ℝ := fun n => ArithmeticFunction.vonMangoldt n
let I := (Finset.Icc 1 N).filter (fun n : ℕ => X*(1-η) ≤ (n:ℝ) ∧ (n:ℝ) ≤ X*(1+η))
let D : (ℕ → ℂ) → (ℕ → ℂ) → ℂ := fun f g =>
 ∑ n ∈ I, ∑ m ∈ I, if n+m ≤ N then ((Λ n*Λ m:ℝ):ℂ)*f n*g m else 0
let Q : ℕ → ℂ := fun r => H (fun c =>
  D (V r 0 c) (V r 0 c) + ∑ i ∈ Finset.range W, D (P r 1 i c) (P r 1 i c))
let C : ℕ → ℕ → ℂ := fun i j => 2*H (fun c => D (P 1 1 i c) (P 1 1 j c))
let S : (ℕ → ℂ) → ℂ := fun f =>
  ∑ n ∈ Finset.Icc 1 N, ∑ m ∈ Finset.Icc 1 (N-n), (f n-1)*(f m-1)
let X₂ : ℂ := 2*H (fun c => ∑ n ∈ Finset.Icc 1 N,
  if X*(1-η) ≤ (n:ℝ) then (Λ n:ℂ)*V 1 0 c n *
    ∑ m ∈ Finset.Icc 1 (N-n), ((Λ m:ℂ)-1) else 0)
∀ σ : ℕ → ℝ, (∀ i, σ i = 1 ∨ σ i = -1) →
 let f : ℝ → ℕ → ℂ := fun c n => (Λ n:ℂ) *
   (1 + if X*(1-η) ≤ (n:ℝ) then ∑ i ∈ Finset.range W, d 1 i (c+(1-σ i)/4) n else 0)
 H (fun c => S (f c) - S (fun n => (Λ n:ℂ))) =
   X₂ + Q 1 + ∑ j ∈ Finset.range W, ∑ i ∈ Finset.range j, (σ i:ℂ)*(σ j:ℂ)*C i j) := by
  intro _ N _ mult X L η A cap W t Γ _ _ B _ _ _ M _ _ J e δ s d P V H Λ I D Q C S X₂ σ hσ f
  have hd (i n : ℕ) : Function.Periodic (fun c => d 1 i c n) 1 := by
    intro c
    have hs (y : ℝ) : s y (c+1) = s y c := snRound δ y c
    simp only [d,hs]
  have hm (i n : ℕ) : snNice (fun c => d 1 i c n) := by
    unfold d
    apply snSum
    intro y
    have hs : Measurable (s y) := by
      unfold s
      fun_prop
    simp only [ite_true]
    exact snTerm (s y) hs (-2*(mult y:ℝ)/Real.sqrt n) (2*(mult y:ℝ)^2/(n:ℝ)) y (Real.log n)
  have he : X*(1-η) + X*(1+η) = (N:ℝ) := by unfold X; ring
  have ht := snIdentity N W _ _ he (fun n => (Λ n:ℂ)) (d 1) hd hm σ hσ
  have hb : D = snB N I (fun n => (Λ n:ℂ)) := by
    funext u v
    simp only [D,snB,Complex.ofReal_mul]
  unfold X₂ Q C
  rw [hb]
  exact ht
