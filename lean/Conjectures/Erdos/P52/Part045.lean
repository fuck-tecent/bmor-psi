import Mathlib
import Conjectures.Erdos.P52.Part034
import Conjectures.Erdos.P52.Part036
import Conjectures.Erdos.P52.Part044

-- Adapted from Rohit Kumar Jha, Apache-2.0, 51ec37a5. Ported to 4.36.

section
namespace ProbeMass
noncomputable section
open Classical Finset MvPolynomial IntegralExpressions TwoTranslations TaylorProbes

variable {α I : Type} {B D : ℝ} {F G : ZPoly α} {x : α → ℤ}

inductive Cost : ZPoly α → ℝ → Prop
  | atom (i : α →₀ ℕ) (c : ℤ) : Cost (monomial i c) |(c:ℝ)|
  | add {F G : ZPoly α} {B D : ℝ} : Cost F B → Cost G D → Cost (F+G) (B+D)
  | relax {F : ZPoly α} {B D : ℝ} : Cost F B → B ≤ D → Cost F D

set_option maxHeartbeats 4000000 in
lemma Cost.nonneg (h : Cost F B) : 0 ≤ B := by
  induction h with
  | atom => exact abs_nonneg _
  | add _ _ hf hg => exact add_nonneg hf hg
  | relax _ h hf => exact hf.trans h

set_option maxHeartbeats 4000000 in
lemma Cost.bound (h : Cost F B) (q : α →₀ ℕ) : |(F.coeff q:ℝ)| ≤ B := by
  induction h with
  | atom i c => rw [coeff_monomial]; split <;> simp
  | add _ _ hf hg => rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,Int.cast_add]; exact (abs_add_le ..).trans (add_le_add hf hg)
  | relax _ h hf => exact hf.trans h

set_option maxHeartbeats 4000000 in
lemma Cost.mul (hf : Cost F B) (hg : Cost G D) : Cost (F*G) (B*D) := by
  induction hf with
  | atom i c =>
    induction hg with
    | atom j d =>
      rw [monomial_mul_monomial]
      simpa only [Int.cast_mul,abs_mul] using Cost.atom (i+j) (c*d)
    | add _ _ hi hj => rw [mul_add,mul_add]; exact hi.add hj
    | relax _ h hi => exact hi.relax (mul_le_mul_of_nonneg_left h (abs_nonneg _))
  | add _ _ hi hj => rw [add_mul,add_mul]; exact hi.add hj
  | relax _ h hi => exact hi.relax (mul_le_mul_of_nonneg_right h hg.nonneg)

set_option maxHeartbeats 4000000 in
lemma Cost.one : Cost (1 : ZPoly α) 1 := by simpa using Cost.atom (α := α) 0 1

set_option maxHeartbeats 4000000 in
lemma Cost.pow (hf : Cost F B) (n : ℕ) : Cost (F^n) (B^n) := by
  induction n with
  | zero => simpa using (Cost.one (α := α))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul hf

set_option maxHeartbeats 4000000 in
lemma Cost.sum {s : Finset I} {f : I → ZPoly α} {b : I → ℝ}
    (h : ∀ i ∈ s, Cost (f i) (b i)) : Cost (∑ i ∈ s, f i) (∑ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.atom (α := α) 0 0)
  | @insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

set_option maxHeartbeats 4000000 in
lemma Cost.prod {s : Finset I} {f : I → ZPoly α} {b : I → ℝ}
    (h : ∀ i ∈ s, Cost (f i) (b i)) : Cost (∏ i ∈ s, f i) (∏ i ∈ s, b i) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Cost.one (α := α))
  | @insert i s hi ih =>
    rw [prod_insert hi,prod_insert hi]
    exact (h i (mem_insert_self ..)).mul (ih fun j hj => h j (mem_insert_of_mem hj))

def Small (x : α → ℤ) (B : ℝ) := ∀ i, |(x i:ℝ)| ≤ B

set_option maxHeartbeats 4000000 in
lemma Cost.variable (h : Small x B) (i : α) :
    Cost (plain x (X i : ZPoly α)) (1+B) := by
  rw [plain_X,Int.cast_id]
  exact (show Cost (X i : ZPoly α) 1 by simpa [X] using Cost.atom (Finsupp.single i 1) 1).add
    ((Cost.atom 0 _).relax (h i))

set_option maxHeartbeats 4000000 in
lemma Cost.basic (h : Small x B) (i : α →₀ ℕ) :
    Cost (plain x (monomial i 1 : ZPoly α)) ((1+B)^i.degree) := by
  rw [monomial_eq,map_one,one_mul,Finsupp.prod,map_prod,Finsupp.degree_apply,← prod_pow_eq_pow_sum]
  simp only [map_pow]
  exact Cost.prod fun j _ => (Cost.variable h j).pow _

set_option maxHeartbeats 4000000 in
lemma at_zero (x : α → ℤ) (G : ZPoly α) : (plain x G).coeff 0 = eval x G := by
  rw [← constantCoeff_eq]
  induction G using MvPolynomial.induction_on with
  | C c => simp
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf => simp [plain_X,hf]

set_option maxHeartbeats 4000000 in
lemma saving (F G : ZPoly α) (q : α →₀ ℕ) (e : ℕ) :
    (G.coeff 0)^(e-q.degree) ∣ (F * G^e).coeff q := by
  induction e generalizing q with
  | zero => simp
  | succ e ih =>
    rw [pow_succ,← mul_assoc,coeff_mul]
    apply Finset.dvd_sum
    rintro ⟨a,b⟩ hab
    have he : a+b = q := HasAntidiagonal.mem_antidiagonal.mp hab
    subst q
    dsimp
    by_cases hb : b = 0
    · subst b
      rw [add_zero]
      refine dvd_trans (pow_dvd_pow _ (show e+1-a.degree ≤ e-a.degree+1 by omega)) ?_
      rw [pow_succ]
      exact mul_dvd_mul (ih a) (dvd_refl _)
    have hpos : 0 < b.degree := Nat.pos_of_ne_zero (mt (Finsupp.degree_eq_zero_iff _).mp hb)
    rw [map_add]
    exact dvd_mul_of_dvd_left ((pow_dvd_pow _ (by omega : e+1-(a.degree+b.degree) ≤ e-a.degree)).trans (ih a)) _

set_option maxHeartbeats 4000000 in
lemma entry_dvd (x : α → ℤ) (G : ZPoly α) (i q : α →₀ ℕ) (e J : ℕ)
    (hq : q.degree ≤ J) :
    (eval x G)^(e-J) ∣ entry x (G^e) i q := by
  rw [entry,map_mul,map_pow,← at_zero]
  exact (pow_dvd_pow _ (Nat.sub_le_sub_left hq e)).trans (saving ..)

set_option maxHeartbeats 4000000 in
lemma entry_bound (h : Small x B) (hb : 0 ≤ B) (H : ZPoly α) (hc : Cost (plain x H) D)
    (i q : α →₀ ℕ) {d : ℕ} (hi : i.degree ≤ d) :
    |(entry x H i q:ℝ)| ≤ (1+B)^d*D := by
  rw [entry,map_mul]
  exact (((Cost.basic h i).mul hc).bound q).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1 ≤ 1+B) hi) hc.nonneg)

end
end ProbeMass
end

section
namespace ProbeSize
noncomputable section
open Classical Finset MvPolynomial IntegralExpressions PatternProbes PivotChart
open TwoTranslations ProbeMass TaylorProbes IntegerDigits IntegerScales ModularTests

variable {ι α β I : Type} {A a K r b J T L D : ℕ} {W B : ℝ}
variable {x : α → ℤ}

set_option maxHeartbeats 4000000 in
lemma assemble_cost (h : Small x B) (hb : 1 ≤ B) (z : α) (d : Fin L → α) :
    Cost (plain x (assemble z d)) ((1+B)^(2*L)) := by
  rw [assemble,map_sum]
  have h1 : 1 ≤ 1+B := by linarith
  have hc (i : Fin L) :
      Cost (plain x (X (d i) * X z ^ i.val)) ((1+B)^L) := by
    rw [map_mul,map_pow]
    refine ((Cost.variable h _).mul ((Cost.variable h _).pow _)).relax ?_
    rw [mul_comm,← pow_succ]
    exact pow_le_pow_right₀ h1 i.isLt
  have h2 : (L:ℝ) ≤ (1+B)^L := by
    have he : (L:ℝ) ≤ 2^L := by exact_mod_cast (Nat.lt_two_pow_self (n := L)).le
    exact he.trans (pow_le_pow_left₀ (by norm_num) (by linarith) _)
  refine (Cost.sum (s := univ) (b := fun _ => (1+B)^L) (fun i _ => hc i)).relax ?_
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,two_mul,pow_add]
  exact mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) _)

set_option maxHeartbeats 4000000 in
lemma budget {a A r b J T L : ℕ} (ha : a ≤ L) (hb : b ≤ r) (hj : J ≤ T) (hp : 0 < L)
    (l : Option β) (hl : l ≠ none → A ≤ L) :
    length a A (3*r*T) (b*T) J l + 2*sizeG A l*(b*T) ≤ 10*(r+1)*T*L := by
  have hJ := hj.trans (Nat.le_mul_of_pos_right T hp)
  cases l with
  | none =>
    simp only [length,expansion,sizeG,Option.elim_none]
    nlinarith [Nat.mul_le_mul_left (3*r*T) ha]
  | some j =>
    have hA := hl (by simp)
    simp only [length,expansion,sizeG,Option.elim_some]
    have he : (A+A)*(3*r*T) + (b*T+2*J)*A + 2*A*(b*T) ≤
        (L+L)*(3*r*T) + (r*T+2*T)*L + 2*L*(r*T) := by gcongr
    linarith [Nat.zero_le (r*T*L),Nat.zero_le (T*L)]

set_option maxHeartbeats 4000000 in
lemma real_bound (hA : 0 < A) (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hd : D ≤ 10*(r+1)*T*digits A K) :
    ((1:ℝ)+base W K)^D ≤ Real.exp (T * scale r A W) := by
  have hk : 0 < (K:ℝ) := by exact_mod_cast hK
  have hw : 0 ≤ W := hk.le.trans hW
  have h : (D:ℝ) ≤ 10*(r+1)*T*(2*A*K) := by
    exact_mod_cast hd.trans (Nat.mul_le_mul_left _ (digit_le hA hK))
  refine (pow_le_pow_left₀ (by positivity) (base_large hK hW).2 D).trans ?_
  rw [← Real.exp_nat_mul,Real.exp_le_exp]
  apply (mul_le_mul_of_nonneg_right h (show 0 ≤ 3*(W/K) by positivity)).trans
  unfold scale
  field_simp
  nlinarith [show 0 ≤ (r:ℝ)*T*A*W by positivity,show 0 ≤ (T:ℝ)*A*W by positivity]

variable {R Q : β → Type} {c : ∀ j, Chart ι (R j) (Q j)}

set_option maxHeartbeats 4000000 in
lemma cost {x : Alphabet ι R Q a A → ℤ} (h : Small x B) (hb : 1 ≤ B)
    (l : Option β) (E : ℕ) : Cost (plain x (multipliers (code c a A) E l))
      ((1+B)^(2*sizeG A l*E)) := by
  rw [multipliers,map_pow,pow_mul]
  apply Cost.pow
  cases l with
  | none =>
    simp only [modulus,Option.elim_none,map_one,sizeG,mul_zero,pow_zero]
    exact Cost.one
  | some j => exact assemble_cost h hb _ _

set_option maxHeartbeats 4000000 in
lemma bound {x : Alphabet ι R Q a A → ℤ}
    (h : ∀ i, |x i| ≤ base W K) (hK : 0 < K) (hW : (K:ℝ) ≤ W)
    (hb : b ≤ r) (hj : J ≤ T) (hL : 0 < L)
    (l : Option β) (ha : a ≤ digits L K) (hl : l ≠ none → A ≤ digits L K)
    (i : Row (Alphabet ι R Q a A) (length a A (3*r*T) (b*T) J)) (q : Exp (Alphabet ι R Q a A) J) :
    |(probes (length a A (3*r*T) (b*T) J) J (multipliers (code c a A) (b*T)) x l i q:ℝ)| ≤
      Real.exp (T*scale r L W) := by
  have h' : Small x (base W K) := by intro j; exact_mod_cast h j
  have hp : (1:ℝ) ≤ base W K := by exact_mod_cast pos W K
  rw [probes,Matrix.of_apply]
  split_ifs with he
  · subst l
    refine (entry_bound h' (by positivity) _ (cost h' hp _ _) _ _ i.2.property).trans ?_
    rw [← pow_add]
    exact real_bound hL hK hW (budget ha hb hj (Nat.succ_pos _) _ hl)
  simpa using (Real.exp_pos (T*scale r L W)).le

set_option maxHeartbeats 4000000 in
lemma divisibility {C : Code α c} (j : β)
    {D : Option β → ℕ} (i : Row α D) (q : Exp α J) :
    (eval x (C.G j))^(b*T-J) ∣ probes D J (multipliers C (b*T)) x (some j) i q := by
  rw [probes,Matrix.of_apply]
  split_ifs
  · exact entry_dvd x (C.G j) i.2.val q.val _ _ q.property
  exact dvd_zero _

end
end ProbeSize
end

section
namespace ProbeSamples
noncomputable section
open Classical Finset TaylorProbes ModularTests LabelSelection

variable {α β I R D : Type} {s C K A J T b r a N : ℕ} {ζ Λ W : ℝ}
variable [Fintype α] [Fintype β] [Fintype R] [Fintype D]

structure Test (x : I → α → ℤ) (H : I → ℝ) (M : I → Option β → Matrix R D ℤ)
    (s C J A : ℕ) (ζ : ℝ) : Prop where
  dim : 0 < Fintype.card D
  ratio : Fintype.card R ≤ A * Fintype.card D
  size : Fintype.card R ≤ A * (J+1)^Fintype.card α
  separate : ∀ i l k, l ≠ k → ∀ a q u, M i l a q * M i k a u = 0
  big : ∀ i l a q, |(M i l a q:ℝ)| ≤ Real.exp (J*H i)
  small : ∀ i a q, |(M i none a q:ℝ)| ≤ Real.exp (ζ*(J*H i))
  factors : ∀ i, ∃ (e : ℕ) (g : β → ℕ), (∀ l, 0 < g l) ∧
    (∀ l a q, (g l:ℤ)^e ∣ M i (some l) a q) ∧
    2*ζ*(J*H i) ≤ e * Real.log (univ.lcm g : ℕ)
  certificates : Often (fun p _ k _ _ _ => Certified x M s (J*p^s) (C*(J*p^s)) p k)

def Batch (β : Type) [Fintype β] (x : I → α → ℤ) (H : I → ℝ)
    (s C J A : ℕ) (ζ : ℝ) : Prop :=
  ∃ (R D : Type) (_ : Fintype R) (_ : Fintype D) (M : I → Option β → Matrix R D ℤ),
    Test x H M s C J A ζ

def Separated (H : Fin N → ℝ) (W Λ : ℝ) :=
  (∀ i, W ≤ H i) ∧ ∀ i j, i < j → Λ*H i ≤ H j

def ceiling (β : Type) [Fintype β] (f L : ℕ) := Fintype.card (Option β) * (L+1)^f

set_option maxHeartbeats 4000000 in
lemma ceiling_pos (β : Type) [Fintype β] (f L : ℕ) : 0 < ceiling β f L := by
  unfold ceiling
  positivity

omit [Fintype D] [Fintype R] in
set_option maxHeartbeats 4000000 in
lemma rows {d : Option β → ℕ} {L t : ℕ} (hd : ∀ l, d l ≤ L*t) :
    Fintype.card (Row α d) ≤ ceiling β (Fintype.card α) L * (t+1)^Fintype.card α := by
  change Fintype.card (Σ l, Exp α (d l)) ≤ _
  rw [Fintype.card_sigma,ceiling,mul_assoc,← mul_pow]
  apply le_trans _ (show (∑ _l : Option β, ((L+1)*(t+1))^Fintype.card α) = _
    from by simp [smul_eq_mul]).le
  apply sum_le_sum
  intro l _
  refine ModularTests.card_le.trans (Nat.pow_le_pow_left ?_ _)
  nlinarith [hd l]

open PatternProbes
def slope (r A s J₀ : ℕ) := 10*(r+1)*((s+1)*J₀)*A

omit [Fintype β] in
set_option maxHeartbeats 4000000 in
lemma length_le {J₀ t : ℕ} (ha : a ≤ A) (hA : 0 < A) (hb : b ≤ r) (l : Option β) :
    length a A (3*r*((s+1)*(J₀*t))) (b*((s+1)*(J₀*t))) (J₀*t) l ≤ slope r A s J₀*t := by
  have hJ : J₀*t ≤ (s+1)*(J₀*t) := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  exact (Nat.le_add_right _ _).trans ((ProbeSize.budget ha hb hJ hA l (fun _ => le_rfl)).trans
    (le_of_eq (by unfold slope; ring)))

set_option maxHeartbeats 4000000 in
lemma dimensions {J₀ t : ℕ} {d : Option β → ℕ} {L : ℕ}
    (hf : Fintype.card α ≤ J₀) (hp : 0 < J₀)
    (hd : ∀ l, d l ≤ L*t) :
    0 < Fintype.card (Exp α (J₀*t)) ∧
    Fintype.card (Row α d) ≤ ceiling β (Fintype.card α) L * Fintype.card (Exp α (J₀*t)) ∧
    Fintype.card (Row α d) ≤ ceiling β (Fintype.card α) L * (J₀*t+1)^Fintype.card α := by
  have h := card_ge (Nat.mul_le_mul_right t hf)
  have hr := rows (α := α) hd
  refine ⟨lt_of_lt_of_le (by positivity) h,hr.trans (Nat.mul_le_mul_left _ h),hr.trans ?_⟩
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right (Nat.le_mul_of_pos_left t hp) _) _)

end
end ProbeSamples
end

section
namespace PrimeProjection
noncomputable section
open Classical Finset MvPolynomial SignedWeights WittTools WittGrading PivotEnergy
open WittEvaluation JetBounds IntegralExpressions TaylorProbes LabelSelection
open SlotCounts (Slot Expn)

variable {α β γ I L K k : Type} [Field K] [Field k] {p s J D : ℕ} [Fact p.Prime]

variable [Algebra k K] (u : K →ₗ[k] k)

def pull : MvPolynomial α K →+ MvPolynomial α k :=
  let e := (AddMonoidAlgebra.coeffLinearEquiv k :
    MvPolynomial α K ≃ₗ[k] (α →₀ ℕ) →₀ K)
  let e' := (AddMonoidAlgebra.coeffLinearEquiv k :
    MvPolynomial α k ≃ₗ[k] (α →₀ ℕ) →₀ k)
  e'.symm.toLinearMap.toAddMonoidHom.comp
    ((Finsupp.mapRange.addMonoidHom u.toAddMonoidHom).comp e.toLinearMap.toAddMonoidHom)

set_option maxHeartbeats 4000000 in
lemma pull_coeff (f : MvPolynomial α K) (a : α →₀ ℕ) : (pull u f).coeff a = u (f.coeff a) :=
  rfl

set_option maxHeartbeats 4000000 in
lemma weight {w : α → ℤ} {d : ℤ} {f : MvPolynomial α K} (hf : Bound w d f) :
    Bound w d (pull u f) := by
  intro i hi
  apply hf
  rw [mem_support_iff] at hi ⊢
  exact fun he => hi (by rw [pull_coeff,he,map_zero])

set_option maxHeartbeats 4000000 in
lemma pull_C (c : K) : pull u (C c : MvPolynomial α K) = C (u c) := by
  ext i
  rw [pull_coeff,coeff_C,coeff_C]
  split <;> simp

set_option maxHeartbeats 4000000 in
lemma pull_mul (f : MvPolynomial α K) (g : MvPolynomial α k) :
    pull u (f * MvPolynomial.map (algebraMap k K) g) = pull u f * g := by
  ext i
  rw [pull_coeff,coeff_mul,map_sum,coeff_mul]
  apply sum_congr rfl
  intro a _
  rw [coeff_map,pull_coeff,mul_comm,← Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]

set_option maxHeartbeats 4000000 in
lemma pull_X (f : MvPolynomial α K) (i : α) : pull u (f * X i) = pull u f * X i := by
  simpa only [map_X] using pull_mul u f (X i)

set_option maxHeartbeats 4000000 in
lemma shift_X (k : Type) [Field k] (p s : ℕ) [Fact p.Prime] (x : α → ℤ) (i : α)
    (j : Fin (s+1)) : shift (pointZ p s k x) (X (i,j)) =
      (vars p (s+1) k i + (x i:W p (s+1) (Scalar α s k))).coeff j := by
  rw [shift,run_X,pointZ,map_intCast]

set_option maxHeartbeats 4000000 in
lemma shift_base (p s : ℕ) [Fact p.Prime] (x : α → ℤ) (i : Slot α s) :
    MvPolynomial.map (algebraMap k K) (shift (pointZ p s k x) (X i)) =
      shift (pointZ p s K x) (X i) := by
  obtain ⟨i,j⟩ := i
  rw [shift_X,shift_X]
  let φ := MvPolynomial.map (σ := Slot α s) (algebraMap k K)
  have he : change p (s+1) φ (vars p (s+1) k i) = vars p (s+1) K i := by
    ext j : 1
    exact map_X (algebraMap k K) (i,j)
  change (change p (s+1) φ (vars p (s+1) k i + (x i:W p (s+1) (Scalar α s k)))).coeff j = _
  rw [map_add,he,map_intCast]

set_option maxHeartbeats 4000000 in
lemma pull_shift (p : ℕ) [Fact p.Prime] (x : α → ℤ) (f : Scalar α s K) :
    pull u (shift (pointZ p s K x) f) = shift (pointZ p s k x) (pull u f) := by
  induction f using MvPolynomial.induction_on with
  | C c => rw [shift_C,pull_C,shift_C]
  | add f g hf hg => simp only [map_add,hf,hg]
  | mul_X f i hf =>
    rw [map_mul,← shift_base (k := k),pull_mul,hf,pull_X,map_mul]

set_option maxHeartbeats 4000000 in
lemma pull_high {x : α → ℤ} {d : ℤ} {f : Scalar α s K} (h : High (pointZ p s K x) d f) :
    High (pointZ p s k x) d (pull u f) := by
  rw [High,← pull_shift]
  exact weight u h

set_option maxHeartbeats 4000000 in
lemma pull_response [Fintype β] (w : β → MvPolynomial α K) (M : Matrix β γ ℤ) (q : γ) :
    pull u (response w M q) = response (fun i => pull u (w i)) M q := by
  rw [response,response,map_sum]
  apply sum_congr rfl
  intro i _
  rw [mul_comm,← zsmul_eq_mul,map_zsmul,zsmul_eq_mul,mul_comm]

set_option maxHeartbeats 4000000 in
lemma descend [Fintype β] {x : I → α → ℤ} {M : I → L → Matrix β γ ℤ}
    (h : Certified x M s J D p K) (k : Type) [Field k] [Algebra k K] :
    Certified x M s J D p k := by
  have hi : Function.Injective (Algebra.linearMap k K) := (algebraMap k K).injective
  obtain ⟨u,hu⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hi)
  have ho : u 1 = 1 := by simpa using LinearMap.congr_fun hu 1
  have hone : pull u (1 : Scalar α s K) = 1 := by
    simpa only [map_one,ho] using pull_C (α := Slot α s) u 1
  intro t r
  obtain ⟨w,hw,hg,he⟩ := h t r
  refine ⟨fun i => pull u (w i),fun i => weight u (hw i),?_,?_⟩
  · intro i l a q
    simpa only [map_sub,pull_response] using pull_high u (hg i l a q)
  intro l q
  simpa only [map_sub,pull_response,apply_ite (pull u),hone,map_zero] using pull_high u (he l q)

set_option maxHeartbeats 4000000 in
theorem prime [Fintype β] [CharP K p] {x : I → α → ℤ} {M : I → L → Matrix β γ ℤ}
    (h : Certified x M s J D p K) : Certified x M s J D p (ZMod p) := by
  let := ZMod.algebra K p
  exact descend h _

end
end PrimeProjection
end

section
namespace ChartChannels
noncomputable section
open Classical Finset SubsetShift WittChart ChartMaps MvPolynomial
  SignedWeights WittGrading FiniteGrading GroupGrading ChartExpansion
  BlockPolynomials BlockMaps BlockTests IntegralExpressions

variable {ι J K : Type} [DecidableEq ι] [Fintype ι] [Fintype J] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p]

abbrev Keys (ι : Type) [Fintype ι] := Fin (Dim ι+1)
abbrev Scalars (J ι K : Type) [Fintype ι] [Field K] := PivotEnergy.Scalar J (Dim ι) K
abbrev Blocks (J ι K : Type) [Field K] := MvPolynomial (J × Slot ι) K

def theta (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) : Hom (Keys ι) (Slot ι) K :=
  aeval (R:=K) (fun i => (last ((integral p (R ι K) g)⁻¹ * chart p X)).coeff i)

def transfer (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : J → G ι ℤ) :
    Hom (J × Keys ι) (J × Slot ι) K := BlockMaps.change (theta p K ∘ g)

def target (g : J → G ι ℤ) (t : J → ℤ) := fun j => g j * middle (t j)
def moveAll (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : J → G ι ℤ) :=
  BlockMaps.change (expand p K ∘ g)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma theta_X (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (g : G ι ℤ) (i : Keys ι) :
    theta p K g (X i) = (last ((integral p (R ι K) g)⁻¹ * chart p X)).coeff i :=
  aeval_X _ _

set_option maxHeartbeats 4000000 in
lemma read_center (p : ℕ) [Fact p.Prime] [CharP K p] (g : G ι ℤ) (t : ℤ) (i : Keys ι) :
    expand p K (g*middle t) (theta p K g (X i)) =
      (last (chart p (X : Slot ι → R ι K)) + (t:RingAt ι p (R ι K))).coeff i := by
  let φ := (expand p K (g*middle t)).toRingHom
  rw [theta_X]
  change φ _ = _
  rw [← WittTools.change_apply,← act_last,map_mul,map_inv,integral_map,act_chart]
  have hx : φ ∘ X = project
      (integral p (R ι K) g * middle (t:RingAt ι p (R ι K)) * chart p X) := by
    funext x
    simp [φ,ChartExpansion.expand,pull,integer_middle]
  rw [hx,recover,add_comm (t:RingAt ι p (R ι K))]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma change_X {α β : Type} (u : J → Hom α β K) (i : J) (x : α) :
    BlockMaps.change u (X (i,x)) = BlockPolynomials.place K i (u i (X x)) :=
  aeval_X _ _

omit [Fintype J] [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma at_origin (p : ℕ) [Fact p.Prime] (K : Type) [Field K] (i : J) :
    WittTools.change p (Dim ι+1) (transfer p K (fun _ : J => (1 : G ι ℤ))).toRingHom
      (WittGrading.vars p (Dim ι+1) K i) =
      WittTools.change p (Dim ι+1) (BlockPolynomials.place K i).toRingHom
        (last (chart p (X : Slot ι → R ι K))) := by
  apply TruncatedWittVector.ext
  intro j
  rw [WittTools.change_apply,coeff_vars,WittTools.change_apply,transfer]
  change BlockMaps.change _ (X (i,j)) = _
  rw [change_X,Function.comp_apply,theta_X,map_one,inv_one,one_mul]
  rfl

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
theorem intertwine (p : ℕ) [Fact p.Prime] [CharP K p] (g : J → G ι ℤ)
    (t : J → ℤ) (f : Scalars J ι K) :
    moveAll p K (target g t) (transfer p K g f) =
      transfer p K (fun _ : J => (1 : G ι ℤ))
        (WittEvaluation.shift (pointZ p (Dim ι) K t) f) := by
  let z := fun _ : J => (1 : G ι ℤ)
  suffices h : (moveAll p K (target g t)).toRingHom.comp (transfer p K g).toRingHom =
      (transfer p K z).toRingHom.comp (WittEvaluation.shift (pointZ p (Dim ι) K t)) from
    DFunLike.congr_fun h f
  apply MvPolynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,WittEvaluation.shift_C,AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom]
    rw [show transfer p K g (C a) = C a from (transfer p K g).commutes a,
      show transfer p K z (C a) = C a from (transfer p K z).commutes a]
    exact (moveAll p K (target g t)).commutes a
  rintro ⟨i,j⟩
  rw [RingHom.comp_apply,RingHom.comp_apply,PrimeProjection.shift_X,
    ← WittTools.change_apply,map_add,map_intCast,at_origin]
  change BlockMaps.change _ (BlockMaps.change _ (X (i,j))) = _
  rw [change_X,BlockMaps.single,Function.comp_apply,Function.comp_apply,target,read_center,
    ← map_intCast (WittTools.change p (Dim ι+1) (BlockPolynomials.place K i).toRingHom),
    ← map_add,WittTools.change_apply]
  rfl

open ChartIndex

def cost (ι : Type) [Fintype ι] (p : ℕ) : Keys ι → ℤ := fun i => (p:ℤ)^i.val

set_option maxHeartbeats 4000000 in
lemma top_degree (g : G ι ℤ) (i : Keys ι) :
    Bound (deg p) ((stepCount ι:ℤ) * cost ι p i) (theta p K g (X i)) := by
  rw [theta_X]
  have hu : Wide (deg p) 1 1 (chart p (X : Slot ι → R ι K)) :=
    chart_bound le_rfl (fun i => Bound.var _ i)
  have hd := ((((at_integer p K (deg p) g).inv le_rfl).mul hu le_rfl).core_bound
    le_rfl univ).slot i
  simpa only [mul_one,card_univ,stepCount,Dim,Nat.cast_add,Nat.cast_one,
    cost,add_comm (1:ℤ), last] using hd

set_option maxHeartbeats 4000000 in
lemma top_order (i : Keys ι) :
    Bound (fun i => -ord p i) (-cost ι p i) (theta p K (1 : G ι ℤ) (X i)) := by
  rw [theta_X,map_one,inv_one,one_mul]
  have hu : Wide (fun i => -ord p i) (-1) 0 (chart p (X : Slot ι → R ι K)) := by
    apply chart_bound (by decide)
    intro j
    have he : GroupGrading.measure p (-1) 0 j = -ord p j := by
      cases j <;> simp [ord,GroupGrading.measure]
    rw [he]
    exact Bound.var _ j
  simpa [cost,last] using (hu.core_bound (by decide) univ).slot i

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma per_block (g : J → G ι ℤ) (j : J) {d : ℤ} {f : Scalars J ι K}
    (h : Bound (localWeight j (cost ι p)) d f) :
    Bound (localWeight j (deg p)) ((stepCount ι:ℤ) * d) (transfer p K g f) := by
  apply BlockMaps.transfer_local (w:=fun i => (stepCount ι:ℤ) * cost ι p i)
  · have hb := h.scale (Nat.cast_nonneg (α:=ℤ) (stepCount ι))
    have he : (fun i => (stepCount ι:ℤ) * localWeight j (cost ι p) i) =
        localWeight j (fun i => (stepCount ι:ℤ) * cost ι p i) := by
      funext i
      simp only [localWeight,mul_ite,mul_zero]
    rw [he] at hb
    exact hb
  exact fun i => top_degree (g j) i

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma all_orders (g : J → G ι ℤ) (t : J → ℤ) {f : Scalars J ι K} {N : ℤ}
    (h : JetBounds.High (pointZ p (Dim ι) K t) (N+1) f) (a : Blocks J ι K) :
    ZeroThrough (ord p) N (moveAll p K (target g t) (a * transfer p K g f)) := by
  rw [map_mul,intertwine]
  have ht : Bound (fun i => -totalWeight J (ord p) i) (-(N+1))
      (transfer p K (fun _ : J => (1 : G ι ℤ))
        (WittEvaluation.shift (pointZ p (Dim ι) K t) f)) := by
    apply BlockMaps.transfer _ h
    intro j i
    simpa [totalWeight,JetBounds.low,WittGrading.place,cost] using
      (top_order (K:=K) (p:=p) (ι:=ι) i)
  have ha : Bound (fun i => -totalWeight J (ord p) i) 0
      (moveAll p K (target g t) a) :=
    Bound.by_var _ (fun i => neg_nonpos.mpr (order_pos i.2 p).le)
  exact (ha.mul ht).mono (by omega)

end
end ChartChannels
end

section
namespace ChartTests
noncomputable section
open Classical Finset SubsetShift WittChart ChartMaps MvPolynomial
  SignedWeights GroupGrading ChartExpansion ChartIndex ChartSections
  BlockPolynomials BlockMaps BlockTests ChartChannels IntegralExpressions

variable {ι J K : Type} [DecidableEq ι] [Fintype ι] [Fintype J] [Field K]
  {p : ℕ} [Fact p.Prime] [CharP K p] {r d l N : ℕ}

abbrev Big (ι : Type) [Fintype ι] [DecidableEq ι] (p d : ℕ) :=
  ↥(large ι p d)
abbrev Tiny (ι : Type) [Fintype ι] [DecidableEq ι] (p r : ℕ) :=
  ↥(small ι p r)
def risk (ι : Type) [Fintype ι] (p r d : ℕ) (bad : Finset J) (j : J) : ℤ :=
  ↑(r*p^Dim ι) + if j ∈ bad then ↑(d*p^Dim ι) else 0

omit [DecidableEq ι] in
set_option maxHeartbeats 4000000 in
lemma risk_total (ι : Type) [Fintype ι] (p r d : ℕ) (bad : Finset J) :
    ∑ j, risk ι p r d bad j =
      (((Fintype.card J*r + bad.card*d)*p^Dim ι:ℕ):ℤ) := by
  unfold risk
  rw [sum_add_distrib,← sum_filter]
  simp [mul_assoc,add_mul]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma on_column (h : small ι p r ⊆ large ι p d) (g : G ι ℤ)
    (bad : Finset J) (j : J) (v : Big ι p d → K)
    (hv : j ∉ bad → v ∈ LinearMap.range (family p K h g)) :
    Localized (ord p) (risk ι p r d bad j) (ChartExpansion.expand p K g) v := by
  by_cases hj : j ∈ bad
  · let hh : large ι p d ⊆ large ι p d := Subset.refl _
    refine ⟨large ι p d,(coordinatesEquiv (integral p K g) hh).symm v,?_,?_⟩
    · intro y
      rw [risk,ite_eq_left hj]
      exact ((measured p y.val).1.trans (mem_large.mp y.property)).trans
        (le_add_of_nonneg_left (by positivity))
    intro x
    exact (congrFun (sections (integral p K g) hh v) x).symm.trans
      (eval_formula g hh v x)
  obtain ⟨b,rfl⟩ := hv hj
  refine ⟨small ι p r,(coordinatesEquiv (integral p K g) h).symm b,?_,eval_formula g h b⟩
  intro y
  rw [risk,ite_eq_right hj,add_zero]
  exact mem_small.mp y.property

def liftIndex (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r) :=
  fun j => (⟨b j,h (b j).property⟩ : Big ι p d)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma degree_atom (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r) (j : J) :
    Bound (localWeight j (deg p)) ((stepCount ι:ℤ) * ↑(r*p^Dim ι))
      (atomAt K (liftIndex h b)) := by
  intro x hx
  rw [atomAt,mem_support_iff,coeff_monomial] at hx
  have he : index (liftIndex h b) = x := of_not_not fun hh => hx (ite_eq_right hh)
  rw [← he,index,one_weight,part_merge]
  exact (measured p (b j).val).2.trans (mul_le_mul_of_nonneg_left
    (mem_small.mp (b j).property) (Nat.cast_nonneg _))

def Per (p l : ℕ) (f : Scalars J ι K) :=
  ∀ j, Bound (localWeight j (cost ι p)) (↑(l*p^Dim ι)) f

set_option maxHeartbeats 4000000 in
lemma shape (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (hd : stepCount ι*(r+l) ≤ d)
    {f : Scalars J ι K} (hf : Per p l f) :
    Shaped (large ι p d) (atomAt K (liftIndex h b) * ChartChannels.transfer p K g f) := by
  intro x hx j
  apply mem_large.mpr
  rw [← one_weight]
  refine (((degree_atom h b j).mul (per_block g j (hf j))) x hx).trans ?_
  rw [← mul_add,← Nat.cast_add,← add_mul,← Nat.cast_mul,← mul_assoc]
  exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ hd)

def reading (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (v : J → Big ι p d → K) : Scalars J ι K →ₗ[K] K :=
  (test v).comp ((LinearMap.mulLeft K (atomAt K (liftIndex h b))).comp
    (ChartChannels.transfer p K g).toLinearMap)

omit [CharP K p] [Fact p.Prime] [DecidableEq ι] [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma per_one : Per p l (1 : Scalars J ι K) :=
  fun _ => (Bound.one _).mono (by positivity)

omit [CharP K p] [Fact p.Prime] [DecidableEq ι] [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma Per.sub {f f' : Scalars J ι K} (hf : Per p l f) (hf' : Per p l f') :
    Per p l (f-f') := fun j => (hf j).sub (hf' j)

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma reading_one (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (v : J → Big ι p d → K) :
    reading h b g v 1 = ∏ j, projectTo K h (v j) (b j) := by
  change test v (atomAt K (liftIndex h b) * ChartChannels.transfer p K g 1) = _
  rw [map_one,mul_one,on_atom]
  rfl

set_option maxHeartbeats 4000000 in
theorem reading_zero (h : small ι p r ⊆ large ι p d) (b : J → Tiny ι p r)
    (g : J → G ι ℤ) (t : J → ℤ) (v : J → Big ι p d → K) (bad : Finset J)
    (hv : ∀ j ∉ bad, v j ∈ LinearMap.range (family p K h (target g t j)))
    (hd : stepCount ι*(r+l) ≤ d)
    (hn : (Fintype.card J*r + bad.card*d)*p^Dim ι ≤ N)
    {f : Scalars J ι K} (hf : Per p l f)
    (hz : JetBounds.High (pointZ p (Dim ι) K t) ((N:ℤ)+1) f) :
    reading h b g v f = 0 := by
  apply BlockTests.kill (r:=risk ι p r d bad) (N:=(N:ℤ)) (w:=ord p)
    (u:=ChartExpansion.expand p K ∘ target g t)
  · exact fun j => on_column h _ bad j (v j) (hv j)
  · rw [risk_total,Nat.cast_le]
    exact hn
  · exact shape h b g hd hf
  exact all_orders g t hz _

end
end ChartTests
end

section
namespace DecodingMatrices
noncomputable section
open Classical Finset SubsetShift WittChart ChartIndex ChartSections MvPolynomial
  SignedWeights BlockPolynomials BlockTests ChartChannels ChartTests IntegralExpressions
  JetBounds TaylorProbes
open scoped Kronecker

variable {ι J K I L U W : Type} [DecidableEq ι] [Fintype ι] [Fintype J] [Field K]
  [Fintype U] [DecidableEq W] {p : ℕ} [Fact p.Prime] [CharP K p] {r d l N : ℕ}

def CertifiedAt (ι : Type) [Fintype ι] (p l N : ℕ) [Fact p.Prime] (K : Type) [Field K]
    (x : I → J → ℤ) (S : I → L → Matrix U W ℤ) :=
  ∀ t : I, ∀ a : W, ∃ w : U → Scalars J ι K,
    (∀ u, Per p l (w u)) ∧
    (∀ i k k' q, High (pointZ p (Dim ι) K (x i)) ((N:ℤ)+1)
      (response w (S i k) q - response w (S i k') q)) ∧
    (∀ k q, High (pointZ p (Dim ι) K (x t)) ((N:ℤ)+1)
      (response w (S t k) q - if a = q then 1 else 0))

def together {B V : Type} (P : J → Matrix V B K) : Matrix (J → V) (J → B) K :=
  Matrix.of fun x y => ∏ j, P j (x j) (y j)

def castMat (K : Type) [Field K] (S : Matrix U W ℤ) : Matrix U W K :=
  S.map Int.cast

def decode (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) :
    Matrix ((J → Tiny ι p r) × W) ((J → Big ι p d) × U) K :=
  Matrix.of fun b v => (atomAt K (liftIndex h b.1) *
    transfer p K g (w b.2 v.2)).coeff (index v.1)

def columns (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (c : J → Tiny ι p r) :=
  fun j v => P j v (c j)

omit [CharP K p] [DecidableEq ι] [Fintype J] [Fact p.Prime] [DecidableEq W] in
set_option maxHeartbeats 4000000 in
lemma response_bound {w : U → Scalars J ι K} (hw : ∀ u, Per p l (w u))
    (S : Matrix U W ℤ) (q : W) : Per p l (response w S q) := by
  intro j
  apply Bound.sum
  intro u _
  have h : Bound (localWeight j (cost ι p)) 0 (S u q : Scalars J ι K) := by
    rw [← map_intCast (C : K →+* Scalars J ι K)]
    exact Bound.const _ _
  exact ((hw u j).mul h).mono (by omega)

omit [CharP K p] [DecidableEq W] in
set_option maxHeartbeats 4000000 in
lemma multiplication (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) (S : Matrix U W ℤ)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K)
    (b c : J → Tiny ι p r) (a q : W) :
    (decode h g w * (together P ⊗ₖ castMat K S)) (b,a) (c,q) =
      reading h b g (columns P c) (response (w a) S q) := by
  rw [Matrix.mul_apply,Fintype.sum_prod_type,sum_comm,response,map_sum]
  apply sum_congr rfl
  intro u _
  have hl : w a u * (S u q : Scalars J ι K) = (S u q : K) • w a u := by
    rw [smul_eq_C_mul,map_intCast,mul_comm]
  rw [hl,map_smul,smul_eq_mul]
  let f := atomAt K (liftIndex h b) * transfer p K g (w a u)
  change ∑ v : J → Big ι p d, f.coeff (index v) *
      ((∏ j, P j (v j) (c j)) * (S u q : K)) =
    (S u q : K) * ∑ v : J → Big ι p d, f.coeff (index v) * ∏ j, P j (v j) (c j)
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => by ring

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma good_columns (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (bad : Finset J)
    (hg : ∀ j ∉ bad, P j = LinearMap.toMatrix' (family p K h (g j)))
    (c : J → Tiny ι p r) :
    ∀ j ∉ bad, columns P c j ∈ LinearMap.range (family p K h (g j)) := by
  intro j hj
  refine ⟨Pi.single (c j) 1,?_⟩
  funext v
  rw [columns,hg j hj,LinearMap.toMatrix'_apply]

omit [CharP K p] [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma projected (h : small ι p r ⊆ large ι p d)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (b c : J → Tiny ι p r) :
    (∏ j, projectTo K h (columns P c j) (b j)) =
      together (fun j => LinearMap.toMatrix' (projectTo K h) * P j) b c := by
  refine prod_congr rfl ?_
  intro j _
  rw [← LinearMap.toMatrix'_mulVec]
  rfl

omit [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma delta (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (P : J → Matrix (Big ι p d) (Tiny ι p r) K)
    (b c : J → Tiny ι p r) (a q : W) :
    reading h b g (columns P c) (if a = q then 1 else 0) =
      (together (fun j => LinearMap.toMatrix' (projectTo K h) * P j)
        ⊗ₖ (1 : Matrix W W K)) (b,a) (c,q) := by
  rw [Matrix.kronecker_apply,Matrix.one_apply]
  split
  · rw [reading_one,projected,mul_one]
  rw [map_zero,mul_zero]

omit [DecidableEq W] in
set_option maxHeartbeats 4000000 in
lemma decode_at (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) (hw : ∀ a u, Per p l (w a u))
    (hd : stepCount ι*(r+l) ≤ d) (S T : Matrix U W ℤ)
    (t : J → ℤ) (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (bad : Finset J)
    (hn : (Fintype.card J*r + bad.card*d)*p^Dim ι ≤ N)
    (hg : ∀ j ∉ bad, P j = LinearMap.toMatrix' (family p K h (target g t j)))
    (hz : ∀ a q, High (pointZ p (Dim ι) K t) ((N:ℤ)+1)
      (response (w a) S q - response (w a) T q)) :
    decode h g w * (together P ⊗ₖ (castMat K S - castMat K T)) = 0 := by
  have he : together P ⊗ₖ (castMat K S - castMat K T) =
      together P ⊗ₖ castMat K S - together P ⊗ₖ castMat K T := by
    ext ⟨x,u⟩ ⟨b,q⟩
    simp only [Matrix.kronecker_apply,Matrix.sub_apply,mul_sub]
  rw [he,Matrix.mul_sub]
  ext ⟨b,a⟩ ⟨c,q⟩
  rw [Matrix.sub_apply,multiplication,multiplication,← map_sub,Matrix.zero_apply]
  exact reading_zero h b g t _ bad (good_columns h _ P bad hg c) hd hn
    ((response_bound (hw a) S q).sub (response_bound (hw a) T q)) (hz a q)

set_option maxHeartbeats 4000000 in
lemma decode_here (h : small ι p r ⊆ large ι p d) (g : J → G ι ℤ)
    (w : W → U → Scalars J ι K) (hw : ∀ a u, Per p l (w a u))
    (hd : stepCount ι*(r+l) ≤ d) (S : Matrix U W ℤ)
    (t : J → ℤ) (P : J → Matrix (Big ι p d) (Tiny ι p r) K) (bad : Finset J)
    (hn : (Fintype.card J*r + bad.card*d)*p^Dim ι ≤ N)
    (hg : ∀ j ∉ bad, P j = LinearMap.toMatrix' (family p K h (target g t j)))
    (hz : ∀ a q, High (pointZ p (Dim ι) K t) ((N:ℤ)+1)
      (response (w a) S q - if a = q then 1 else 0)) :
    decode h g w * (together P ⊗ₖ castMat K S) =
      together (fun j => LinearMap.toMatrix' (projectTo K h) * P j)
        ⊗ₖ (1 : Matrix W W K) := by
  ext ⟨b,a⟩ ⟨c,q⟩
  rw [multiplication,← delta h g,← sub_eq_zero,← map_sub]
  have hh : Per p l (if a = q then (1 : Scalars J ι K) else 0) := by
    split
    · exact per_one
    exact fun j => Bound.zero _ _
  exact reading_zero h b g t _ bad (good_columns h _ P bad hg c) hd hn
    ((response_bound (hw a) S q).sub hh) (hz a q)

def Robust {B V M : Type} [Fintype V] (β : ℝ) (S : I → L → Matrix U W K) (first : L)
    (π : Matrix B V K) (F : I → J → M → Matrix V B K) :=
  ∀ (t : I) (mask : J → M), ∃ D : Matrix ((J → B) × W) ((J → V) × U) K,
    ∀ (i : I) (P : J → Matrix V B K) (bad : Finset J),
      (bad.card : ℝ) ≤ β * Fintype.card J →
      (∀ j ∉ bad, P j = F i j (mask j)) →
      (∀ k, D * (together P ⊗ₖ (S i first - S i k)) = 0) ∧
      (i = t → D * (together P ⊗ₖ S i first) =
        together (fun j => π * P j) ⊗ₖ (1 : Matrix W W K))

set_option maxHeartbeats 4000000 in
theorem decoder {M : Type} {x : I → J → ℤ} {S : I → L → Matrix U W ℤ}
    (h : small ι p r ⊆ large ι p d) (ht : CertifiedAt ι p l N K x S) (first : L)
    (β : ℝ) (φ : M → G ι ℤ) (hd : stepCount ι*(r+l) ≤ d)
    (hn : ∀ b : ℕ, (b : ℝ) ≤ β * Fintype.card J →
      (Fintype.card J*r + b*d)*p^Dim ι ≤ N) :
    Robust β (fun i k => castMat K (S i k)) first (LinearMap.toMatrix' (projectTo K h))
      (fun i j m => LinearMap.toMatrix' (family p K h (φ m * middle (x i j)))) := by
  intro t mask
  choose w hw he hr using ht t
  let g := φ ∘ mask
  refine ⟨decode h g w,?_⟩
  intro i P bad hb hg
  refine ⟨fun k => decode_at h g w hw hd _ _ (x i) P bad (hn _ hb) hg
    (fun a q => he a i first k q),?_⟩
  rintro rfl
  exact decode_here h g w hw hd _ (x i) P bad (hn _ hb) hg (fun a q => hr a first q)

end
end DecodingMatrices
end

section
namespace WittEquivariance
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
  GradedRetraction EncodedTests PairLayers
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Fintype J] [Field K] [Infinite K]
  {p s D r : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {E : Slot J s → Scalar I s K} {limit : Slot I s → ℕ} {A : I → J → ℤ}

omit [Fintype I] [Fintype J] [PerfectRing K p] [CharP K p] in
set_option maxHeartbeats 4000000 in
lemma swap (p : ℕ) [Fact p.Prime] (u v f : Scalar I s K) :
    action p K u (action p K v f) = action p K v (action p K u f) := by
  rw [← Module.End.mul_apply,← map_mul,mul_comm,map_mul,Module.End.mul_apply]

set_option maxHeartbeats 4000000 in
lemma rest (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    (he : ∀ i f, pairing p K (E i) f = (pull p s K A f).coeff (key p i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K)
    {u : Scalar I s K} (hu : u ∈ through I s p D K) :
    pull p s K A (action p K u (transpose hd R f)) = action p K (R.L u) f := by
  have ht : pull p s K A (action p K u (transpose hd R f)) ∈ through J s p D K :=
    preserve p A 1 (action_small u (small hd R _))
  apply simple_ext hd ht (action_small _ hf)
  intro x hx
  clear hx ht
  induction x using on_exponents generalizing f with
  | zero =>
    rw [show mon K (0 : Expn J s) = 1 from rfl,pair_one,pair_one,pull_null]
    exact by_pairs hd R hu f
  | next x i ih =>
    rw [mon,monomial_add_single,pow_one,paired,paired,operate,operate,
      EncodedTests.derivative A i _ (he i),swap,interchange hd R hE hf,
      DistributionBasis.moves]
    have hi : jet p (key p i) f ∈ through J s p D K := by
      rw [← operate]
      exact action_small _ hf
    exact ih hi

set_option maxHeartbeats 4000000 in
theorem equivariant (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    (he : ∀ i f, pairing p K (E i) f = (pull p s K A f).coeff (key p i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K) (z : Points J p s K) :
    shift (encode A z) (transpose hd R f) = transpose hd R (shift z f) := by
  apply ext_right hd (LocalInverse.shift_bound _ (small hd R _)) (small hd R _)
  intro u hu
  rw [by_pairs hd R hu]
  change (action p K u (shift (encode A z) (transpose hd R f))).coeff 0 =
    (action p K (R.L u) (shift z f)).coeff 0
  rw [← displace,← displace,shift_null,shift_null,← pull_at,rest hd R hE he hf hu]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma low_ok (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    {f : Scalar J s K} {b : ℤ} (hf : Bound (low p) b f) :
    Bound (low p) b (transpose hd R f) := by
  intro x hx
  obtain ⟨y,hy,hn⟩ := DualSupport.on_right hd (small hd R _) hx
  have hD := hy.le.trans (belongs.mp (small hd R _) _ hx)
  rw [by_pairs hd R (basis_mem K hD),raw f,map_sum] at hn
  obtain ⟨z,hz,he⟩ := exists_ne_zero_of_sum_ne_zero hn
  rw [map_smul] at he
  have he' : pairing p K (R.L (mon K y)) (mon K z) ≠ 0 := by
    intro he'; exact he (by rw [he',smul_zero])
  rw [raw (R.L (mon K y)),map_sum,LinearMap.sum_apply] at he'
  obtain ⟨v,hv,hc⟩ := exists_ne_zero_of_sum_ne_zero he'
  rw [map_smul,LinearMap.smul_apply] at hc
  have hm : value p (mon K v) (mon K z) ≠ 0 := by
    intro h
    have h' : pairing p K (mon K v) (mon K z) = 0 := h
    exact hc (by rw [h',smul_zero])
  have ht : weight (wt p) z = weight (wt p) x :=
    (equal_weight hm).symm.trans ((R.grade (basis_one K (wt p) y) _ hv).trans hy)
  have hb := hf _ hz
  rw [low_eq,w_deg,ht] at hb
  rwa [low_eq,w_deg]

set_option maxHeartbeats 4000000 in
theorem jet_ok (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D limit)
    (hE : ∀ i, Layer (wt p) (wt p i) (E i))
    (he : ∀ i f, pairing p K (E i) f = (pull p s K A f).coeff (key p i))
    {f : Scalar J s K} (hf : f ∈ through J s p D K) {z : Points J p s K} {b : ℤ}
    (h : High z b f) : High (encode A z) b (transpose hd R f) := by
  rw [High,equivariant hd R hE he hf]
  exact low_ok hd R h

end
end WittEquivariance
end

section
namespace ProbeConversion
noncomputable section
open Classical Finset MvPolynomial SignedWeights PivotEnergy
  DistributionBasis DistributionDegrees WittDual WittEvaluation JetBounds WittEncoding
  GradedRetraction EncodedTests PairLayers WittEquivariance IntegralExpressions
  ChartTests ChartChannels DecodingMatrices TaylorProbes BlockPolynomials
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K U W L X ι : Type} [Fintype ι] [Fintype I] [Fintype J]
  [Field K] [Infinite K] {p s q N D : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]
  {E : Slot J s → Scalar I s K} {A : I → J → ℤ}

def cap (p q : ℕ) (x : Slot I s) := q * p^(s-x.2.val)

def axis (i : I) : I → ℤ := fun j => if j = i then 1 else 0

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma spent {x : Expn I s} (h : ∀ j, x j < cap p q j) (i : I) :
    weight (DistributionDegrees.score p (axis i)) x ≤ (↑((s+1)*q*p^s):ℤ) := by
  rw [Finsupp.weight_apply,Finsupp.sum_fintype _ _ (by simp),Fintype.sum_prod_type,
    sum_eq_single_of_mem i (mem_univ _)]
  · have hm (j : Fin (s+1)) :
        x (i,j) • DistributionDegrees.score p (axis i) (i,j) ≤ (↑(q*p^s):ℤ) := by
      have ht := Nat.mul_le_mul_right (p^j.val) (h (i,j)).le
      simp only [cap,mul_assoc,← pow_add,Nat.sub_add_cancel (show j.val ≤ s from
        Nat.le_of_lt_succ j.isLt)] at ht
      simp only [DistributionDegrees.score,WittGrading.place,axis,ite_true,zero_mul, add_zero,one_mul,nsmul_eq_mul]
      exact_mod_cast ht
    refine (sum_le_sum (s:=univ) (fun j _ => hm j)).trans ?_
    simp [mul_assoc]
  intro j _ hj
  simp [DistributionDegrees.score,axis,hj,WittGrading.place]

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma channel (hd : D < p^(s+1)) (R : Retract (wt p) (wt p) E D (cap p q))
    (f : Scalar J s K) (i : I) :
    Bound (DistributionDegrees.score p (axis i)) (↑((s+1)*q*p^s)) (transpose hd R f) := by
  intro x hx
  obtain ⟨y,hy,hn⟩ := DualSupport.right hd (small hd R f) hx (axis i)
  rw [← hy]
  have hb : weight (wt p) y ≤ D :=
    le_of_not_gt (fun he => hn (too_heavy (small hd R f) he))
  rw [by_pairs hd R (basis_mem K hb)] at hn
  exact spent (lost R (by intro he; exact hn (by rw [he,map_zero]; rfl))) i

omit [Fintype J] in
set_option maxHeartbeats 4000000 in
lemma all_channels (hd : D < p^(WittChart.Dim ι+1))
    {E : Slot J (WittChart.Dim ι) → Scalars I ι K}
    (R : Retract (wt p) (wt p) E D (cap p q))
    (f : Scalars J ι K) :
    Per p ((WittChart.Dim ι+1)*q) (transpose hd R f) := by
  intro i
  have he : localWeight i (cost ι p) =
      (DistributionDegrees.score p (axis i) : Slot I (WittChart.Dim ι) → ℤ) := by
    funext a
    by_cases h : a.1 = i <;>
      simp [localWeight,cost,DistributionDegrees.score,WittGrading.place,axis,h]
  rw [he]
  exact channel hd R f i

def code (A : I → J → ℤ) (x : J → ℤ) (i : I) := ∑ j, A i j * x j

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma point (p s : ℕ) [Fact p.Prime] (K : Type) [Field K] (A : I → J → ℤ) (x : J → ℤ) :
    pointZ p s K (code A x) = encode A (pointZ p s K x) := by
  funext i
  simp [pointZ,code,encode]

variable [Fintype U]

omit [Fintype I] [Fintype J] [Infinite K] in
set_option maxHeartbeats 4000000 in
lemma answer (T : Scalar J s K →ₗ[K] Scalar I s K)
    (w : U → Scalar J s K) (M : Matrix U W ℤ) (a : W) :
    T (response w M a) = response (T ∘ w) M a := by
  rw [response,response,map_sum]
  apply sum_congr rfl
  intro u _
  rw [mul_comm,mul_comm (Function.comp _ _ _),← map_intCast (C : K →+* Scalar J s K),
    ← map_intCast (C : K →+* Scalar I s K),← smul_eq_C_mul,← smul_eq_C_mul,map_smul]
  rfl

omit [Fintype J] [Infinite K] [CharP K p] [Fact p.Prime] [PerfectRing K p] in
set_option maxHeartbeats 4000000 in
lemma answer_degree {w : U → Scalar J s K} (hw : ∀ i, Bound (deg p) D (w i))
    (M : Matrix U W ℤ) (a : W) : Bound (deg p) D (response w M a) := by
  apply Bound.sum
  intro u _
  rw [← map_intCast (C : K →+* Scalar J s K)]
  exact ((hw u).mul (Bound.const _ _)).mono (by omega)

open WittChart (Dim)

def Systems (A : I → J → ℤ) (K : Type) [Field K] (s p q D : ℕ) :=
  ∀ E : Slot J s → Scalar I s K, (∀ i, Layer (wt p) (wt p i) (E i)) →
    (∀ i j t, (E (j,t)).coeff (Finsupp.single (i,t) 1) = (A i j : K)) →
    Nonempty (Retract (wt p) (wt p) E D (cap p q))

set_option maxHeartbeats 4000000 in
theorem convert_certificate [DecidableEq W] (ι : Type) [Fintype ι]
    (hd : D < p^(Dim ι+1)) (hA : Systems A K (Dim ι) p q D)
    {x : X → J → ℤ} {M : X → L → Matrix U W ℤ}
    (h : Certified x M (Dim ι) N D p K) :
    CertifiedAt ι p ((Dim ι+1)*q) N K (code A ∘ x) M := by
  obtain ⟨E,hE,hc,he⟩ := EncodedTests.symbols (K:=K) p (Dim ι) A
  obtain ⟨R⟩ := hA E hE hc
  intro t a
  obtain ⟨w,hw,hz,hr⟩ := h t a
  refine ⟨transpose hd R ∘ w,fun u => all_channels (ι:=ι) hd R (w u),?_,?_⟩
  · intro i l k b
    have hb : response w (M i l) b - response w (M i k) b ∈ through J (Dim ι) p D K :=
      (answer_degree hw (M i l) b).sub (answer_degree hw (M i k) b)
    have hu := jet_ok hd R hE he hb (hz i l k b)
    rw [map_sub,answer,answer,← point] at hu
    exact hu
  intro l b
  have hb : (response w (M t l) b - if a = b then 1 else 0) ∈
      through J (Dim ι) p D K := by
    refine Bound.sub (answer_degree hw (M t l) b) ?_
    split
    · exact (Bound.one _).mono (Nat.cast_nonneg _)
    exact Bound.zero _ _
  have hr' : High (pointZ p (Dim ι) K (x t)) ((N:ℤ)+1)
      (response w (M t l) b - if a = b then 1 else 0) := by
    by_cases ha : a = b
    · simpa only [ite_eq_left ha] using hr l b
    simpa only [ite_eq_right ha] using hr l b
  have hu := jet_ok hd R hE he hb hr'
  rw [map_sub,answer,apply_ite (transpose hd R),keep_one,map_zero,← point] at hu
  exact hu

end
end ProbeConversion
end

section
namespace LevelSplitting
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits PivotEnergy
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Field K] {p s d D q : ℕ}

def picked (h : Fin (s+1)) (x : Expn I s) : I →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => x (i,h))

def rest (h : Fin (s+1)) (x : Expn I s) : Expn I s :=
  Finsupp.equivFunOnFinite.symm (fun i => if i.2 = h then 0 else x i)

set_option maxHeartbeats 4000000 in
lemma pick_add (h : Fin (s+1)) (x y : Expn I s) :
    picked h (x+y) = picked h x + picked h y := by ext i; rfl

set_option maxHeartbeats 4000000 in
lemma rest_add (h : Fin (s+1)) (x y : Expn I s) :
    rest h (x+y) = rest h x + rest h y := by
  ext i
  by_cases hi : i.2 = h <;> simp [rest,hi]

set_option maxHeartbeats 4000000 in
lemma pick_in (h : Fin (s+1)) (i : I) (n : ℕ) :
    picked h (Finsupp.single (i,h) n) = Finsupp.single i n := by
  ext j
  simp [picked,Finsupp.single_apply]

set_option maxHeartbeats 4000000 in
lemma rest_in (h : Fin (s+1)) (i : I) (n : ℕ) :
    rest h (Finsupp.single (i,h) n) = 0 := by
  ext ⟨j,t⟩
  by_cases ht : t = h
  · simp [rest,ht]
  simp [rest,ht]

set_option maxHeartbeats 4000000 in
lemma pick_out {h k : Fin (s+1)} (hk : k ≠ h) (i : I) (n : ℕ) :
    picked h (Finsupp.single (i,k) n) = 0 := by
  ext j
  simp [picked,hk]

set_option maxHeartbeats 4000000 in
lemma rest_out {h k : Fin (s+1)} (hk : k ≠ h) (i : I) (n : ℕ) :
    rest h (Finsupp.single (i,k) n) = Finsupp.single (i,k) n := by
  ext ⟨j,t⟩
  by_cases ht : t = h <;> simp [rest,ht,Finsupp.single_apply,hk]

set_option maxHeartbeats 4000000 in
lemma pick_zero (h : Fin (s+1)) : picked h (0 : Expn I s) = 0 := by ext i; rfl
set_option maxHeartbeats 4000000 in
lemma rest_zero (h : Fin (s+1)) : rest h (0 : Expn I s) = 0 := by ext i; simp [rest]

set_option maxHeartbeats 4000000 in
lemma by_level (p : ℕ) (h : Fin (s+1)) (x : Expn I s) :
    weight (wt p) x = weight (wt p) (rest h x) + weight (ones I) (picked h x)*p^h.val := by
  induction x using DistributionBasis.on_exponents with
  | zero => simp [pick_zero,rest_zero]
  | next x y ih =>
    obtain ⟨i,t⟩ := y
    rw [map_add,rest_add,pick_add,map_add,map_add,ih,add_mul]
    by_cases he : t = h
    · subst t
      simp [pick_in,rest_in,Finsupp.weight_single,ones,wt,add_assoc]
    rw [pick_out he,rest_out he,map_zero,zero_mul]
    omega

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma resize {f : MvPolynomial I K} (h : Layer (ones I) d f) (m : ℕ) :
    Layer (fun _ => m) (d*m) f := by
  intro x hx
  rw [← h _ hx]
  simp [Finsupp.weight_apply,Finsupp.sum,ones,sum_mul]

variable {A : I → J → K} (h : Fin (s+1)) (Z : J → Scalar I s K) (R : Dilation.Line A d q)

def val (x : Expn I s) : Scalar I s K :=
  mon K (rest h x) * aeval Z (R.L (mon K (picked h x)))

def process : Scalar I s K →ₗ[K] Scalar I s K := op (val h Z R)

set_option maxHeartbeats 4000000 in
lemma apply_mon (x : Expn I s) : process h Z R (mon K x) = val h Z R x := on_mon _ _

set_option maxHeartbeats 4000000 in
lemma unit : process h Z R 1 = 1 := by
  rw [← mon_zero (Slot I s) K,apply_mon,val,pick_zero,rest_zero,mon_zero,mon_zero,
    R.unit,map_one,mul_one]

set_option maxHeartbeats 4000000 in
lemma grade (hp : ∀ j, Layer (wt p) (p^h.val) (Z j)) {n : ℕ} {f : Scalar I s K}
    (hf : Layer (wt p) n f) : Layer (wt p) n (process h Z R f) := by
  refine grading ?_ hf
  intro x
  rw [val,by_level p h x]
  exact mul_at (basis_one K _ _) (subst_at (resize (R.grade (basis_one K _ _)) _) hp)

def misses (h : Fin (s+1)) (f : Scalar I s K) :=
  ∀ x ∈ f.support, ∀ i, x (i,h) = 0

set_option maxHeartbeats 4000000 in
lemma factor_mon (x : Expn I s) (hx : ∀ i, x (i,h) = 0) (f : Scalar I s K) :
    process h Z R (mon K x * f) = mon K x * process h Z R f := by
  have ha : picked h x = 0 := by ext i; exact hx i
  have hb : rest h x = x := by
    ext ⟨i,t⟩
    by_cases he : t = h <;> simp [rest,he,hx]
  apply extend_all
  intro y
  rw [← mon_sum,apply_mon,apply_mon,val,val,rest_add,pick_add,ha,hb,zero_add,mon_sum,mul_assoc]

set_option maxHeartbeats 4000000 in
lemma factor {a : Scalar I s K} (ha : misses h a) (f : Scalar I s K) :
    process h Z R (a * f) = a * process h Z R f := by
  rw [monomials a,sum_mul,map_sum,sum_mul]
  apply sum_congr rfl
  intro x hx
  rw [smul_mul_assoc,map_smul,factor_mon h Z R x (ha x hx),smul_mul_assoc]

set_option maxHeartbeats 4000000 in
lemma deleted (i : I) (f : Scalar I s K) : process h Z R (X (i,h)^q * f) = 0 := by
  rw [monomials f,mul_sum,map_sum]
  apply sum_eq_zero
  intro x _
  have he : X (i,h)^q * mon K x = mon K (x+Finsupp.single (i,h) q) := by
    unfold mon
    rw [monomial_add_single,mul_comm]
  rw [mul_smul_comm,map_smul,he,apply_mon,val,pick_add,pick_in]
  unfold mon
  rw [
    monomial_add_single,mul_comm _ (X i ^ q),R.delete,map_zero,mul_zero,smul_zero]

def line (A : I → J → K) (j : J) (h : Fin (s+1)) : Scalar I s K :=
  ∑ i, A i j • X (i,h)

set_option maxHeartbeats 4000000 in
lemma linear (j : J) (x : Expn I s)
    (hx : 1 + weight (ones I) (picked h x) ≤ d) :
    process h Z R (line A j h * mon K x) = Z j * process h Z R (mon K x) := by
  have hh := R.act j (basis_one K (ones I) (picked h x)) hx
  have he :
      process h Z R (line A j h * mon K x) =
        mon K (rest h x) * aeval Z (R.L (Dilation.form A j * mon K (picked h x))) := by
    rw [line,Dilation.form,sum_mul,map_sum,sum_mul,map_sum,map_sum,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_mul_assoc,map_smul,← mon_step,apply_mon,val,pick_add,pick_in,rest_add,rest_in, add_zero,mon_step,smul_mul_assoc,map_smul,map_smul,mul_smul_comm]
  rw [he,hh,map_mul,aeval_X,apply_mon,val,mul_left_comm]

set_option maxHeartbeats 4000000 in
lemma linear_all (p : ℕ) [Fact p.Prime] (j : J) {n : ℕ} {f : Scalar I s K}
    (hf : Layer (wt p) n f) (hd : p^h.val+n ≤ D) (hr : D/p^h.val ≤ d) :
    process h Z R (line A j h * f) = Z j * process h Z R f := by
  apply extend_layer hf
  intro x hx
  apply linear
  refine le_trans ?_ hr
  rw [Nat.le_div_iff_mul_le (pow_pos (Fact.out : Nat.Prime p).pos _),add_mul,one_mul]
  have he := by_level p h x
  omega

end
end LevelSplitting
end

section
namespace LevelDiagonal
noncomputable section
open Classical Finset MvPolynomial SignedWeights EncodedTests DistributionDegrees
  GradedRetraction ExponentOperators ExponentDigits PivotEnergy LevelSplitting
open SlotCounts (Expn Slot wt)
open Finsupp (weight)

variable {I J K : Type} [Fintype I] [Field K] {p s d D q : ℕ} [Fact p.Prime]
  {A : I → J → K} {E : Slot J s → Scalar I s K}

structure Tri (p : ℕ) (A : I → J → K) (E : Slot J s → Scalar I s K) : Prop where
  pure : ∀ x, Layer (wt p) (wt p x) (E x)
  first : ∀ i j t, (E (j,t)).coeff (Finsupp.single (i,t) 1) = A i j

def gap (A : I → J → K) (E : Slot J s → Scalar I s K) (h : Fin (s+1)) (j : J) :=
  E (j,h) - line A j h

def corrected (A : I → J → K) (E : Slot J s → Scalar I s K) (h : Fin (s+1)) (j : J) :=
  line A j h - gap A E h j

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma line_weight (A : I → J → K) (p : ℕ) (j : J) (h : Fin (s+1)) :
    Layer (wt p) (p^h.val) (line A j h) :=
  sum_at fun i _ => smul_at (variable_at K (wt p) (i,h)) _

omit [Fact p.Prime] in
set_option maxHeartbeats 4000000 in
lemma correction (hE : Tri p A E) (h : Fin (s+1)) (j : J) :
    Layer (wt p) (p^h.val) (corrected A E h j) :=
  sub_at (line_weight A p j h) (sub_at (hE.pure (j,h)) (line_weight A p j h))

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma isolate {h : Fin (s+1)} {x : Expn I s} {i : I}
    (hx : weight (wt p) x ≤ p^h.val) (hi : x (i,h) ≠ 0) : x = Finsupp.single (i,h) 1 := by
  let y := x - Finsupp.single (i,h) 1
  have he : y + Finsupp.single (i,h) 1 = x :=
    tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.pos_of_ne_zero hi))
  rw [← he,map_add,Finsupp.weight_single,one_smul,wt] at hx
  change weight (wt p) y + p^h.val ≤ p^h.val at hx
  have hy : y = 0 := DistributionBasis.weight_zero (p:=p) (by omega)
  rw [hy,zero_add] at he
  exact he.symm

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma before (hE : Tri p A E) (j : J) {h t : Fin (s+1)} (ht : t.val < h.val) :
    misses h (E (j,t)) := by
  intro x hx i
  have he : weight (wt p) x < p^h.val :=
    (hE.pure (j,t) x hx).trans_lt (Nat.pow_lt_pow_right (Fact.out : Nat.Prime p).one_lt ht)
  by_contra hn
  rw [isolate he.le hn,Finsupp.weight_single,one_smul] at he
  exact (lt_irrefl _) he

set_option maxHeartbeats 4000000 in
lemma independent (hE : Tri p A E) (h : Fin (s+1)) (j : J) : misses h (gap A E h j) := by
  intro x hx i
  have he : weight (wt p) x = p^h.val :=
    sub_at (hE.pure (j,h)) (line_weight A p j h) x hx
  by_contra hn
  rw [isolate he.le hn,gap,line,mem_support_iff] at hx
  apply hx
  rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,hE.first,coeff_sum,
    sum_eq_single_of_mem i (mem_univ _)]
  · simp [coeff_X]
  intro k _ hk
  simp [coeff_X,Finsupp.single_eq_single_iff,hk]

omit [Fintype I] in
set_option maxHeartbeats 4000000 in
lemma misses_power {h t : Fin (s+1)} (ht : t ≠ h) (i : I) (n : ℕ) :
    misses h ((X (i,t) : Scalar I s K)^n) := by
  intro x hx j
  rw [mem_support_iff,coeff_X_pow] at hx
  have he : Finsupp.single (i,t) n = x := Classical.byContradiction fun hn => hx (ite_eq_right hn)
  rw [← he,Finsupp.single_eq_of_ne (by simp [Ne.symm ht])]

set_option maxHeartbeats 4000000 in
lemma misses_form (A : I → J → K) {h t : Fin (s+1)} (ht : t ≠ h) (j : J) :
    misses h (line A j t) := by
  intro x hx i
  rw [line,mem_support_iff,coeff_sum] at hx
  obtain ⟨k,_,hk⟩ := exists_ne_zero_of_sum_ne_zero hx
  rw [coeff_smul] at hk
  have hv : x ∈ ((X (k,t) : Scalar I s K)^1).support := by
    rw [pow_one,mem_support_iff]
    exact fun h => hk (by rw [h,smul_zero])
  exact misses_power ht k 1 x hv i

set_option maxHeartbeats 4000000 in
theorem straighten (hE : Tri p A E) (h : Fin (s+1)) (R : Dilation.Line A d q)
    (j : J) {n : ℕ} {f : Scalar I s K} (hf : Layer (wt p) n f)
    (hd : p^h.val+n ≤ D) (hr : D/p^h.val ≤ d) :
    process h (corrected A E h) R (E (j,h) * f) =
      line A j h * process h (corrected A E h) R f := by
  have he : E (j,h) = line A j h + gap A E h j := by unfold gap; abel
  rw [he,add_mul,map_add,linear_all _ _ _ _ _ hf hd hr,
    factor _ _ _ (independent hE h j),← add_mul]
  unfold corrected
  rw [sub_add_cancel]

end
end LevelDiagonal
end
