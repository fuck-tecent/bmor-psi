import Conjectures.Erdos.P455.Part2
/- Adapted for v4.36 from Will Howe, Grant Huffman, Jensen Kohlmeyer and Liam Kruer,
Superquadratic growth of sequences of primes with nondecreasing gaps,
H0W4RD-dev/erdos-455-proof at 2d9c4cfe3adc4c772cda22c89b4123e03001fd2a. -/

/-!
# A deterministic determinant inequality over the integers

For each prime, each occupied cell contributes at most h² different
Taylor coefficients of order below h to a nonzero term of the
determinant. Summing the resulting divisibility over distinct primes
costs at most the bit length of the determinant.
-/

namespace Bounty

open Finset Matrix
namespace IntegralDet

noncomputable section
open Classical

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {p h N : ℕ}

theorem filtered (M : Matrix ι ι ℤ) (c : ι → κ → ℤ)
    (R : ι → κ → ι → ℤ) (w : ι → κ → ℕ)
    (hrow : ∀ i, M i = ∑ a, c i a • R i a)
    (hval : ∀ i a, (p:ℤ)^(w i a) ∣ c i a)
    (hs : ∀ r : ι → κ, Function.Injective (fun i => R i (r i)) → N ≤ ∑ i, w i (r i)) :
    (p:ℤ)^N ∣ M.det := by
  let d := Matrix.detRowAlternating (n := ι) (R := ℤ)
  change (p:ℤ)^N ∣ d.toMultilinearMap (fun i => M i)
  rw [show (fun i => M i) = (fun i => ∑ a, c i a • R i a) from funext hrow]
  rw [MultilinearMap.map_sum (g := fun i a => c i a • R i a)]
  refine dvd_sum (fun r _ => ?_)
  change (p:ℤ)^N ∣ d (fun i => c i (r i) • R i (r i))
  rw [d.map_smul_univ (fun i => c i (r i)) (fun i => R i (r i)),smul_eq_mul]
  by_cases hh : Function.Injective (fun i => R i (r i))
  · apply dvd_mul_of_dvd_left
    refine (pow_dvd_pow (p:ℤ) (hs r hh)).trans ?_
    rw [← prod_pow_eq_pow_sum]
    exact prod_dvd_prod_of_dvd _ _ fun i _ => hval i _
  · rw [d.map_eq_zero_of_not_injective _ hh,mul_zero]
    exact dvd_zero _

abbrev Grid (m : ℕ) := Fin m × Fin m
abbrev Cell (p : ℕ) := ZMod p × ZMod p

def red (p x y : ℕ) : Cell p := (x,y)
def entry (x y a b : ℕ) : ℤ := (x:ℤ)^a * (y:ℤ)^b
def row (m x y : ℕ) (s : Grid m) : ℤ := entry x y s.1 s.2

def basisTerm (x a s : ℕ) : ℤ := (x:ℤ)^(s-a) * (s.choose a:ℤ)
def offset (p x a : ℕ) : ℤ := ((↑(p*(x/p))):ℤ)^a

theorem taylor (p x : ℕ) {m : ℕ} (s : Fin m) :
    (x:ℤ)^s.val = ∑ a : Fin m, offset p x a * basisTerm (x % p) a s := by
  let f := fun a => offset p x a * basisTerm (x % p) a s
  rw [Fin.sum_univ_eq_sum_range f]
  have hf : (∑ a ∈ range (s.val+1), f a) = ∑ a ∈ range m, f a := by
    refine sum_subset (range_mono s.isLt) ?_
    intro a _ ha
    have h : s.val < a := by rw [mem_range] at ha;omega
    simp [f,basisTerm,Nat.choose_eq_zero_of_lt h]
  rw [← hf]
  have he : (x:ℤ) = ↑(p*(x/p)) + (↑(x % p):ℤ) := by
    rw [add_comm,← Nat.cast_add,Nat.mod_add_div]
  nth_rw 1 [he]
  rw [add_pow]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

variable {m : ℕ}

def taylorRow (z : Cell p) (a s : Grid m) : ℤ :=
  basisTerm z.1.val a.1 s.1 * basisTerm z.2.val a.2 s.2

def factor (p x y : ℕ) (a : Grid m) : ℤ :=
  offset p x a.1 * offset p y a.2

def order (a : Grid m) : ℕ := a.1.val+a.2.val

theorem factor_dvd (p x y : ℕ) (a : Grid m) :
    (p:ℤ)^(order a) ∣ factor p x y a := by
  rw [factor,order,pow_add]
  exact mul_dvd_mul (pow_dvd_pow_of_dvd (by rw [Nat.cast_mul];exact dvd_mul_right _ _) _)
    (pow_dvd_pow_of_dvd (by rw [Nat.cast_mul];exact dvd_mul_right _ _) _)

theorem expand (p x y : ℕ) :
    row m x y = ∑ a : Grid m, factor p x y a • taylorRow (red p x y) a := by
  ext s
  rw [Finset.sum_apply,Fintype.sum_prod_type,row,entry,taylor p x s.1,taylor p y s.2,sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp only [Pi.smul_apply,smul_eq_mul,factor,taylorRow,red,ZMod.val_natCast]
  exact mul_mul_mul_comm _ _ _ _

def hits (z : Grid m → Cell p) (A : Finset (Cell p)) := {i ∈ (univ : Finset (Grid m)) | z i ∈ A}

theorem weight (z : Grid m → Cell p) (A : Finset (Cell p)) (h : ℕ) (r : Grid m → Grid m)
    (hi : Function.Injective (fun i => taylorRow (z i) (r i))) :
    h*(#(hits z A) - #A*h^2) ≤ ∑ i, order (r i) := by
  let T := hits z A
  let L := {i ∈ T | order (r i) < h}
  let f := fun i => (z i,((r i).1.val,(r i).2.val))
  have hb : #L ≤ #A*h^2 := by
    rw [sq,← card_range h,← card_product,← card_product]
    apply card_le_card_of_injOn f
    · intro i hh
      obtain ⟨h₁,h₂⟩ := mem_filter.mp hh
      unfold order at h₂
      exact mem_product.mpr ⟨(mem_filter.mp h₁).2,
        mem_product.mpr ⟨mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_right _ _) h₂),
          mem_range.mpr (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) h₂)⟩⟩
    · intro i _ j _ he
      have hz : z i = z j := congrArg Prod.fst he
      have hr : r i = r j := Prod.ext
        (Fin.ext (congrArg (fun x => x.2.1) he)) (Fin.ext (congrArg (fun x => x.2.2) he))
      apply hi
      simp only [hz,hr]
  have hc : #(T \ L) + #L = #T := card_sdiff_add_card_eq_card (filter_subset _ _)
  calc
    _ ≤ h*#(T \ L) := Nat.mul_le_mul_left _ (by change #T - _ ≤ _;omega)
    _ = ∑ _i ∈ T \ L, h := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ i ∈ T \ L, order (r i) := by
      refine sum_le_sum fun i hh => ?_
      obtain ⟨ht,hl⟩ := mem_sdiff.mp hh
      exact le_of_not_gt (fun he => hl (mem_filter.mpr ⟨ht,he⟩))
    _ ≤ _ := sum_le_sum_of_subset (subset_univ _)

def evaluation (x y : Grid m → ℕ) : Matrix (Grid m) (Grid m) ℤ :=
  Matrix.of (fun i => row m (x i) (y i))

theorem list_dvd (x y : Grid m → ℕ) (A : Finset (Cell p)) (h : ℕ) :
    p^(h*(#(hits (fun i => red p (x i) (y i)) A) - #A*h^2)) ∣
      (evaluation x y).det.natAbs := by
  have he := filtered (p := p) (evaluation x y) (fun i => factor p (x i) (y i))
    (fun i => taylorRow (red p (x i) (y i))) (fun _ => order) (fun _ => expand _ _ _)
    (fun _ => factor_dvd _ _ _) (weight _ A h)
  simpa only [Int.natAbs_pow,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr he

theorem det_bound (M : Matrix ι ι ℤ) (b : ι → ℕ) (hb : ∀ i j, (M i j).natAbs ≤ b j) :
    M.det.natAbs ≤ (Fintype.card ι).factorial * ∏ j, b j := by
  rw [det_apply']
  refine (Int.natAbs_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _s : Equiv.Perm ι, ∏ j, b j := by
      refine sum_le_sum fun s _ => ?_
      rw [Int.natAbs_mul,Int.cast_id,Int.units_natAbs,one_mul,← Int.natAbsHom_apply,map_prod]
      exact prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun j _ => hb (s j) j)
    _ = _ := by rw [sum_const,smul_eq_mul,card_univ,Fintype.card_perm]

theorem grid_card (m : ℕ) : Fintype.card (Grid m) = m^2 := by
  simp [Grid,sq]

theorem eval_bound {x y : Grid m → ℕ} {T : ℕ}
    (hx : ∀ i, x i ≤ 2^T) (hy : ∀ i, y i ≤ 2^T) :
    (evaluation x y).det.natAbs ≤ 2^((2+2*T)*m*m^2) := by
  have hh : ∀ i s, ((evaluation x y) i s).natAbs ≤ 2^(2*T*m) := by
    intro i s
    simp only [evaluation,of_apply,row,entry,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    calc
      _ ≤ (2^T)^s.1.val * (2^T)^s.2.val :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (hx _) _) (Nat.pow_le_pow_left (hy _) _)
      _ ≤ _ := by
        rw [← pow_add,← pow_mul,mul_comm 2 T,mul_assoc]
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.mul_le_mul_left _ (by omega)
  have ht := det_bound (evaluation x y) (fun _ => 2^(2*T*m)) hh
  rw [prod_const,card_univ,grid_card] at ht
  have hn : (m^2).factorial ≤ (2^(2*m))^(m^2) := by
    apply (Nat.factorial_le_pow _).trans
    apply Nat.pow_le_pow_left
    rw [mul_comm 2 m,pow_mul]
    exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
  refine ht.trans ((Nat.mul_le_mul_right _ hn).trans ?_)
  rw [← pow_mul,← pow_mul,← pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by ring))

theorem combine_primes {F : Finset ℕ} {f : ℕ → ℕ} (hp : ∀ p ∈ F, Nat.Prime p)
    (hd : ∀ p ∈ F, p^(f p) ∣ N) : (∏ p ∈ F, p^(f p)) ∣ N := by
  induction F using Finset.induction_on with
  | empty => simp
  | @insert p A ha ih =>
    have h₁ := hp p (mem_insert_self _ _)
    have h₂ := fun a (h : a ∈ A) => hp a (mem_insert_of_mem h)
    have hc : Nat.Coprime (p^(f p)) (∏ a ∈ A, a^(f a)) := by
      apply Nat.coprime_prod_right_iff.mpr
      intro a h
      exact Nat.Coprime.pow _ _ ((Nat.coprime_primes h₁ (h₂ _ h)).mpr
        (fun he => ha (he ▸ h)))
    rw [prod_insert ha]
    exact hc.mul_dvd_of_dvd_of_dvd (hd p (mem_insert_self _ _))
      (ih h₂ (fun a h => hd a (mem_insert_of_mem h)))

theorem combined_bound {F : Finset ℕ} {f : ℕ → ℕ} {k : ℕ}
    (hp : ∀ p ∈ F, Nat.Prime p) (hd : ∀ p ∈ F, p^(f p) ∣ N)
    (hn : 0 < N) (hu : N ≤ 2^k) : (∑ p ∈ F, f p) ≤ k := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [← prod_pow_eq_pow_sum]
  have he : (∏ p ∈ F, 2^(f p)) ≤ ∏ p ∈ F, p^(f p) :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _)
      (fun p hh => Nat.pow_le_pow_left (hp p hh).two_le _)
  exact he.trans ((Nat.le_of_dvd hn (combine_primes hp hd)).trans hu)

/-- A deterministic sieve inequality for an integer evaluation matrix. -/
theorem list_bound {x y : Grid m → ℕ} {F : Finset ℕ} {T : ℕ}
    (hx : ∀ i, x i ≤ 2^T) (hy : ∀ i, y i ≤ 2^T)
    (hn : (evaluation x y).det ≠ 0) (hp : ∀ p ∈ F, Nat.Prime p)
    (A : ∀ p : ℕ, Finset (Cell p)) (h : ℕ) :
    h*(∑ p ∈ F, #(hits (fun i => red p (x i) (y i)) (A p))) ≤
      (2+2*T)*m*m^2 + h*(∑ p ∈ F, #(A p)*h^2) := by
  let n := fun p => #(hits (fun i => red p (x i) (y i)) (A p))
  have hc := combined_bound (f := fun p => h*(n p - #(A p)*h^2)) hp
    (fun p _ => list_dvd x y (A p) h) (Int.natAbs_pos.mpr hn) (eval_bound hx hy)
  refine le_trans (b := (∑ p ∈ F, h*(n p - #(A p)*h^2)) +
    h*(∑ p ∈ F, #(A p)*h^2)) ?_ (Nat.add_le_add_right hc _)
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun p _ => ?_
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  change n p ≤ n p - _ + _
  omega

end

end IntegralDet
end Bounty

/-!
# A deterministic selection of rows

A maximal set of usable rows yields either a nonsingular matrix or a
small nonzero integer linear form. This implies that the entire set
of points meeting too many residue lists lies on a single curve.
-/

namespace Bounty

open Finset Matrix IntegralDet
namespace RankTest

noncomputable section
open Classical

variable {ι α : Type*} [Fintype ι] [DecidableEq ι]

theorem replace (M : Matrix ι ι ℤ) (i : ι) (v : ι → ℤ) :
    (M.updateRow i v).det = ∑ j, M.adjugate j i * v j := by
  rw [← det_transpose,← updateCol_transpose,← cramer_apply,cramer_eq_adjugate_mulVec,
    ← adjugate_transpose]
  rfl

/-- Fill the rows one at a time. When no further replacement works, the
corresponding column of the adjugate gives a small integer relation. -/
theorem fill (X : Finset α) (v : α → ι → ℤ) (b : ι → ℕ)
    (hb : ∀ j, 0 < b j) (hv : ∀ x ∈ X, ∀ j, (v x j).natAbs ≤ b j) (I : Finset ι) :
    (∃ M : Matrix ι ι ℤ, M.det ≠ 0 ∧ (∀ i j, (M i j).natAbs ≤ b j) ∧
      ∀ i ∈ I, ∃ x ∈ X, M i = v x) ∨
    (∃ c : ι → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ (Fintype.card ι).factorial * ∏ k, b k) ∧
      ∀ x ∈ X, ∑ j, c j * v x j = 0) := by
  induction I using Finset.induction_on with
  | empty =>
    left
    refine ⟨1, by rw [det_one];decide,?_,by simp⟩
    intro i j
    rw [Matrix.one_apply]
    split
    · exact hb j
    · exact Nat.zero_le _
  | @insert i I hi ih =>
    rcases ih with ⟨M,hd,hm,hI⟩ | hs
    · by_cases he : ∃ x ∈ X, (M.updateRow i (v x)).det ≠ 0
      · obtain ⟨x,hx,hn⟩ := he
        left
        refine ⟨M.updateRow i (v x),hn,?_,?_⟩
        · intro a j
          rw [updateRow_apply]
          split
          · exact hv x hx j
          · exact hm a j
        · intro a ha
          rcases mem_insert.mp ha with rfl | ha'
          · exact ⟨x,hx,updateRow_self⟩
          · rw [updateRow_ne (show a ≠ i from fun h => hi (h ▸ ha'))]
            exact hI a ha'
      · right
        push Not at he
        refine ⟨fun j => M.adjugate j i,?_,?_,fun x hx => (replace M i (v x)).symm.trans
          (he x hx)⟩
        · intro hh
          apply hd
          have hs := replace M i (M i)
          rw [updateRow_eq_self] at hs
          rw [hs]
          exact sum_eq_zero fun j _ => by
            have h : M.adjugate j i = 0 := congrFun hh j
            rw [h,zero_mul]
        · intro j
          change (M.adjugate j i).natAbs ≤ _
          rw [adjugate_apply]
          apply det_bound
          intro a k
          rw [updateRow_apply]
          split
          · rw [Pi.single_apply]
            split
            · exact hb k
            · exact Nat.zero_le _
          · exact hm a k
    · exact Or.inr hs

theorem selection (X : Finset α) (v : α → ι → ℤ) (b : ι → ℕ)
    (hb : ∀ j, 0 < b j) (hv : ∀ x ∈ X, ∀ j, (v x j).natAbs ≤ b j) :
    (∃ f : ι → α, (∀ i, f i ∈ X) ∧ (Matrix.of (fun i => v (f i))).det ≠ 0) ∨
    (∃ c : ι → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ (Fintype.card ι).factorial * ∏ k, b k) ∧
      ∀ x ∈ X, ∑ j, c j * v x j = 0) := by
  rcases fill X v b hb hv univ with ⟨M,hM,_,h⟩ | hs
  · left
    choose f hf he using fun i => h i (mem_univ i)
    refine ⟨f,hf,?_⟩
    rwa [show Matrix.of (fun i => v (f i)) = M from
      Matrix.ext fun i j => congrFun (he i).symm j]
  · exact Or.inr hs

variable {m T h R : ℕ} {F : Finset ℕ}

def Value (c : Grid m → ℤ) (x y : ℕ) := ∑ j, c j * IntegralDet.row m x y j

def heightMax (m T : ℕ) := 2^((2+2*T)*m*m^2)

theorem resolution (X : Finset α) (x y : α → ℕ) (m : ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T) :
    (∃ f : Grid m → α, (∀ i, f i ∈ X) ∧
      (evaluation (fun i => x (f i)) (fun i => y (f i))).det ≠ 0) ∨
    (∃ c : Grid m → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ heightMax m T) ∧
      ∀ t ∈ X, Value c (x t) (y t) = 0) := by
  let b := fun _ : Grid m => 2^(2*T*m)
  have hb (t : α) (ht : t ∈ X) (s : Grid m) : (IntegralDet.row m (x t) (y t) s).natAbs ≤ b s := by
    simp only [IntegralDet.row,entry,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
    calc
      _ ≤ (2^T)^s.1.val * (2^T)^s.2.val :=
        Nat.mul_le_mul (Nat.pow_le_pow_left (hx t ht) _) (Nat.pow_le_pow_left (hy t ht) _)
      _ ≤ b s := by
        unfold b
        rw [← pow_add,← pow_mul,mul_comm 2 T,mul_assoc]
        apply Nat.pow_le_pow_right (by decide)
        exact Nat.mul_le_mul_left _ (by omega)
  rcases selection X (fun t => IntegralDet.row m (x t) (y t)) b (fun _ => by unfold b;positivity) hb
    with ⟨f,hf,hd⟩ | ⟨c,hc,hb',he⟩
  · exact Or.inl ⟨f,hf,hd⟩
  · refine Or.inr ⟨c,hc,fun s => (hb' s).trans ?_,he⟩
    unfold b heightMax
    rw [prod_const,card_univ,grid_card]
    have hn : (m^2).factorial ≤ (2^(2*m))^(m^2) := by
      apply (Nat.factorial_le_pow _).trans
      apply Nat.pow_le_pow_left
      rw [mul_comm 2 m,pow_mul]
      exact Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
    refine (Nat.mul_le_mul_right _ hn).trans ?_
    rw [← pow_mul,← pow_mul,← pow_add]
    exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by ring))

def freq (F : Finset ℕ) (A : ∀ p, Finset (Cell p)) (x y : ℕ) :=
  #{p ∈ F | red p x y ∈ A p}

structure Fit (m T h R : ℕ) (F : Finset ℕ) (A : ∀ p, Finset (Cell p)) : Prop where
  pm : 0 < m
  ph : 0 < h
  prime : ∀ p ∈ F, Nat.Prime p
  many : 2*R*(2+2*T)*m ≤ h*#F
  small : ∀ p ∈ F, 2*R*#(A p)*h^2 ≤ m^2

variable {A : ∀ p, Finset (Cell p)}

theorem screen (fit : Fit m T h R F A) {x y : Grid m → ℕ}
    (hx : ∀ i, x i ≤ 2^T) (hy : ∀ i, y i ≤ 2^T)
    (hn : (evaluation x y).det ≠ 0) :
    R*(∑ i, freq F A (x i) (y i)) ≤ m^2*#F := by
  have hd := IntegralDet.list_bound hx hy hn fit.prime A h
  have he : ∑ i, freq F A (x i) (y i) =
      ∑ p ∈ F, #(hits (fun i => red p (x i) (y i)) (A p)) := by
    simp only [freq,hits,card_filter]
    rw [sum_comm]
  rw [← he] at hd
  have ha : 2*R*(∑ p ∈ F, #(A p)*h^2) ≤ #F*m^2 := by
    rw [mul_sum,← smul_eq_mul (#F) (m^2),← sum_const]
    refine sum_le_sum fun p hp => ?_
    rw [← mul_assoc]
    exact fit.small p hp
  apply Nat.le_of_mul_le_mul_left _ fit.ph
  linarith only [Nat.mul_le_mul_left (2*R) hd,Nat.mul_le_mul_right (m^2) fit.many,
    Nat.mul_le_mul_left h ha]

theorem witness (fit : Fit m T h R F A) (X : Finset α) (x y : α → ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T)
    (hf : ∀ t ∈ X, #F < R*freq F A (x t) (y t)) :
    ∃ c : Grid m → ℤ, c ≠ 0 ∧ (∀ j, (c j).natAbs ≤ heightMax m T) ∧
      ∀ t ∈ X, Value c (x t) (y t) = 0 := by
  rcases resolution X x y m hx hy with ⟨f,hi,hd⟩ | hs
  · have h₁ := screen fit (x := fun i => x (f i)) (y := fun i => y (f i))
      (fun i => hx _ (hi i)) (fun i => hy _ (hi i)) hd
    have hu : (univ : Finset (Grid m)).Nonempty := by
      rw [← card_pos,card_univ,grid_card]
      exact pow_pos fit.pm _
    have h₂ := sum_lt_sum_of_nonempty hu (fun i _ => hf _ (hi i))
    rw [← mul_sum,sum_const,smul_eq_mul,card_univ,grid_card] at h₂
    exact (not_lt.mpr h₁ h₂).elim
  · exact hs

/-- R times the size of any algebraic subset is at most N. -/
def Sparse (X : Finset α) (x y : α → ℕ) (m T R N : ℕ) :=
  ∀ U ⊆ X, ∀ c : Grid m → ℤ, c ≠ 0 → (∀ j, (c j).natAbs ≤ heightMax m T) →
    (∀ t ∈ U, Value c (x t) (y t) = 0) → R*#U ≤ N

theorem sieve {M N : ℕ} (fit : Fit m T h (2*M) F A) (X : Finset α) (x y : α → ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T) (hc : #X ≤ N)
    (hs : Sparse X x y m T (2*M) N) :
    M*(∑ t ∈ X, freq F A (x t) (y t)) ≤ N*#F := by
  let g := fun t => freq F A (x t) (y t)
  let high := fun t => #F < 2*M*g t
  let U := X.filter high
  have hu : U ⊆ X := filter_subset _ _
  obtain ⟨c,hc₁,hc₂,he⟩ := witness fit U x y
    (fun t ht => hx t (hu ht)) (fun t ht => hy t (hu ht)) (fun _ ht => (mem_filter.mp ht).2)
  have hhi := hs U hu c hc₁ hc₂ he
  have h₁ : ∑ t ∈ U, g t ≤ #U*#F := by
    rw [← smul_eq_mul,← sum_const]
    exact sum_le_sum fun _ _ => card_filter_le _ _
  have h₂ : 2*M*(∑ t ∈ X with ¬high t, g t) ≤ N*#F := by
    rw [mul_sum]
    apply le_trans (b := ∑ _ ∈ X.filter (fun t => ¬high t), #F)
    · exact sum_le_sum fun t ht => le_of_not_gt (mem_filter.mp ht).2
    · rw [sum_const,smul_eq_mul]
      exact Nat.mul_le_mul_right _ ((card_filter_le _ _).trans hc)
  change M * (∑ t ∈ X, g t) ≤ _
  rw [← sum_filter_add_sum_filter_not X high g]
  unfold U at *
  linarith only [Nat.mul_le_mul_right (#F) hhi,Nat.mul_le_mul_left (2*M) h₁,h₂]

theorem sieve' {M N : ℕ} (fit : Fit m T h (2*M) F A) (X : Finset α) (x y : α → ℕ)
    (hx : ∀ t ∈ X, x t ≤ 2^T) (hy : ∀ t ∈ X, y t ≤ 2^T) (hc : #X ≤ N)
    (hs : Sparse X x y m T (2*M) N) :
    M*(∑ p ∈ F, #{t ∈ X | red p (x t) (y t) ∈ A p}) ≤ N*#F := by
  have hh := sieve fit X x y hx hy hc hs
  simp only [freq,card_filter] at *
  rw [sum_comm]
  exact hh

end

end RankTest
end Bounty

/-!
# The reduction to nonconcentration on algebraic curves

All numerical hypotheses of the determinant and collision estimates
hold at the two specified scales. Every remaining application to a
prime sequence is included in a single statement, CurveBound.
-/

namespace Bounty

open Finset Filter ConvexPrimes Bounty.Cycle Scales Paths Intervals Sizes Encoding
  Collisions IntegralDet RankTest
namespace PlaneLists

noncomputable section
open Classical

variable {q : ℕ → ℕ} {a i o j H K n C : ℕ} {A : ∀ p, Finset (Cell p)}

def heightBits (a : ℕ) := 3*2^a
def width (a : ℕ) := 2^(2^a)
def lossFactor (a : ℕ) := 2^(2^(a-a/16))
def cut (a j : ℕ) := 2^(a+j/4)

/-- A local interval and a set of times with a one-sided bound on the
increase of the gaps. -/
structure Piece (q : ℕ → ℕ) (i a H K : ℕ) (X : Finset ℕ) : Prop where
  large : width a ≤ i
  upper : q (i+2*width a) ≤ 2^(2^(K*a))
  drift : Slope q i (width a) ≤ H*width a
  inside : ∀ t ∈ X, t < width a
  slow : ∀ t ∈ X, Calm q (i+t) H (width a)

/-- Each nonzero polynomial of degree polynomial in log(width)
vanishes on only a small subset of a prime path. -/
def Restriction (a H K : ℕ) : Prop :=
  ∀ (q : ℕ → ℕ) (i : ℕ) (X : Finset ℕ), Valid q → Piece q i a H K X →
    ∀ m : ℕ, m ≤ 2^(K*a) →
    ∀ c : Grid m → ℤ, c ≠ 0 → (∀ j, (c j).natAbs ≤ heightMax m (heightBits a)) →
    (∀ t ∈ X, Value c t (Height q i t) = 0) → lossFactor a * #X ≤ width a

def CurveBound : Prop :=
  ∀ H K : ℕ, 0 < H → 0 < K → ∀ᶠ a : ℕ in atTop, Restriction a H K

theorem cut_large (hj : 1200 ≤ j) (a : ℕ) :
    2*(2*10^9)*(2+2*heightBits a)*Y j ≤ cut a j * #(S j) := by
  have hg := grows hj
  have hx : 10^14*j ≤ 2^(j/4) := by
    calc
      _ ≤ 2^50*2^(j/20) := Nat.mul_le_mul (by norm_num) (by omega)
      _ ≤ _ := by rw [← pow_add];exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^a := by positivity
  have hl : 2*(2*10^9)*(2+2*heightBits a)*(400*j) ≤ cut a j := by
    rw [heightBits,cut,pow_add]
    have hh := Nat.mul_le_mul_left (2^a) hx
    linarith only [hh,Nat.mul_le_mul_left j hp]
  refine le_trans (Nat.mul_le_mul_left _ (mass_card (by omega : 0 < j))) ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ hl

theorem small_fit (hj : 1200 ≤ j) (ha : ∀ p ∈ S j, #(A p)*W j ≤ p^2) :
    Fit (Y j) (heightBits (j/10)) (cut (j/10) j) (2*10^9) (S j) A := by
  refine ⟨by unfold Y; positivity,by unfold cut; positivity,new_primes j,
    cut_large hj _,?_⟩
  intro p hp
  have hh : 2*(2*10^9)*(cut (j/10) j)^2 ≤ W j := by
    refine (Nat.mul_le_mul_right _ (show 2*(2*10^9) ≤ 2^32 by norm_num)).trans ?_
    rw [cut,W,← pow_mul,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine le_trans ?_ ((ha _ hp).trans (Nat.pow_le_pow_left (numbers hj hp).2.2 2))
  rw [mul_comm (2*(2*10^9)),mul_assoc]
  exact Nat.mul_le_mul_left _ hh

theorem large_fit (hj : 1200 ≤ j) (ha : ∀ p ∈ S j, #(A p) ≤ e j) :
    Fit (Y j) (heightBits (10*j)) (cut (10*j) j) (2*10^9) (S j) A := by
  refine ⟨by unfold Y; positivity,by unfold cut; positivity,new_primes j,
    cut_large hj _,?_⟩
  intro p hp
  refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (ha p hp))).trans ?_
  rw [e,← mul_assoc (2*(2*10^9)) 200,mul_assoc]
  refine (Nat.mul_le_mul_right _ (show 2*(2*10^9)*200 ≤ 2^40 by norm_num)).trans ?_
  rw [cut,Y,← pow_mul,← pow_add,← pow_add,← pow_mul]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem small_factor (hj : 1200 ≤ j) : 2*10^9 ≤ lossFactor (j/10) := by
  refine le_trans (by norm_num : 2*10^9 ≤ 2^32) ?_
  apply Nat.pow_le_pow_right (by decide)
  exact le_trans (by omega : 32 ≤ j/10-j/10/16) Nat.lt_two_pow_self.le

theorem large_factor (hj : 1200 ≤ j) : L j*(2*10^9) ≤ lossFactor (10*j) := by
  refine (Nat.mul_le_mul_left _ (show 2*10^9 ≤ 2^32 by norm_num)).trans ?_
  rw [L,lossFactor,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  have hb : 2*budget j ≤ 2^(10*j-10*j/16) := by
    rw [budget,← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h₀ : 32 ≤ budget j :=
    le_trans (by omega : 32 ≤ 9*j+j/4) Nat.lt_two_pow_self.le
  omega

def exponent (K : ℕ) := 2000*(K+1)

theorem scale (hj : 1200 ≤ j) (ha : j/10 ≤ a) (K : ℕ) :
    Y j ≤ 2^(exponent K*a) ∧ 4*(Y j)^K ≤ 2^(exponent K*a) := by
  have hh : 100*j + 2 ≤ 2000*a := by omega
  constructor
  · rw [Y,exponent]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith
  · rw [Y,exponent,← pow_mul,show 4 = 2^2 by norm_num,← pow_add]
    apply Nat.pow_le_pow_right (by decide)
    nlinarith

theorem block_upper (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j)
    (ha : j/10 ≤ a) {t : ℕ} (ht : t ≤ n+n) :
    q t ≤ 2^(2^(exponent K*a)) := by
  have hy := Y_large j (by omega)
  have hle : j ≤ n := le_trans (by omega : j ≤ Y j) ((lt_start j).le.trans hw.low)
  have hh := (h.secant 0 (n+n)).2
  rw [zero_add] at hh
  have hv : q t ≤ n^3+(n+n)*(n*n) :=
    ((h.1.monotone ht).trans hh).trans (Nat.add_le_add hw.first
      (Nat.mul_le_mul_left _ (hw.last.trans (Nat.mul_le_mul_right _ (hc.trans hle)))))
  have hn : 3 ≤ n := by omega
  calc
    _ ≤ n^4 := by
      linarith [Nat.mul_le_mul_right (n^3) hn]
    _ ≤ (2^((Y j)^K))^4 := Nat.pow_le_pow_left hw.high _
    _ ≤ _ := by
      rw [← pow_mul,mul_comm _ 4]
      exact Nat.pow_le_pow_right (by decide) (scale hj ha K).2

theorem bit_bounds {X : Finset ℕ} (h : Valid q) (w : Piece q i a H K X)
    (hH : H ≤ width a) {t : ℕ} (ht : t ∈ X) :
    t ≤ 2^(heightBits a) ∧ Height q i t ≤ 2^(heightBits a) := by
  have hh := w.inside _ ht
  have he : 2^(heightBits a) = (width a)^3 := by
    rw [width,heightBits,← pow_mul,mul_comm 3]
  rw [he]
  refine ⟨hh.le.trans (Nat.le_self_pow (by decide) _), (height_le h _ _).trans ?_⟩
  have hu := (Nat.sub_le_sub_right (h.gap_mono (Nat.add_le_add_left hh.le i)) (gap q i)).trans
    w.drift
  refine (Nat.mul_le_mul hh.le (hu.trans (Nat.mul_le_mul_right _ hH))).trans ?_
  exact le_of_eq (by ring)

theorem Piece.sub {X Y : Finset ℕ} (w : Piece q i a H K X) (hy : Y ⊆ X) :
    Piece q i a H K Y :=
  ⟨w.large,w.upper,w.drift,fun _ ht => w.inside _ (hy ht),fun _ ht => w.slow _ (hy ht)⟩

theorem sparse_image {α : Type*} {U : Finset α} {x : α → ℕ} (h : Valid q)
    (w : Piece q i a H (exponent K) (U.image x))
    (hj : 1200 ≤ j) (ha : j/10 ≤ a) (hr : Restriction a H (exponent K))
    (hi : Function.Injective x) (N L : ℕ) (hL : 0 < L)
    (hn : width a ≤ L*N) (hc : L*(2*10^9) ≤ lossFactor a) :
    Sparse U x (fun t => Height q i (x t)) (Y j) (heightBits a) (2*10^9) N := by
  intro V hv c hc' hb he
  have ht := hr q i (V.image x) h (w.sub (image_mono x hv)) _ (scale hj ha K).1 c hc' hb
    (by
      intro u hu
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hu
      exact he t ht)
  rw [card_image_of_injective _ hi] at ht
  apply Nat.le_of_mul_le_mul_left _ hL
  rw [← mul_assoc]
  exact ((Nat.mul_le_mul_right _ hc).trans ht).trans hn

theorem short_piece (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j)
    {u : ℕ} (hu : u ∈ centers q o C (plan j)) :
    Piece q (o+u) (j/10) (limit C) (exponent K)
      ((allowed (b j) (mask q o C (B j)) u).image Fin.val) := by
  obtain ⟨_,h₁,h₂⟩ := (mem_filter.mp hu).2
  change u+b j ≤ B j at h₁
  change Calm q (o+u) (limit C) (2*B j) at h₂
  have hn := hw.left
  have hb := (sizes hj).2.trans hw.low
  have hr := hw.right
  have he : width (j/10) = b j := rfl
  refine ⟨by rw [he];omega,block_upper h hw hj hc le_rfl (by rw [he];omega),
    h₂ _ (by rw [he];omega),?_,?_⟩
  · intro t ht
    obtain ⟨r,_,rfl⟩ := mem_image.mp ht
    exact r.isLt
  · intro t ht
    obtain ⟨r,hr',rfl⟩ := mem_image.mp ht
    have hm : Calm q (o+(u+r.val)) (limit C) (2*B j) := (mem_filter.mp hr').2
    rw [add_assoc]
    exact fun a ha => hm _ (by rw [he] at ha;omega)

theorem long_piece (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) {X : Finset ℕ} (hx : X ⊆ centers q o C (plan j)) :
    Piece q o (10*j) (limit C) (exponent K) X := by
  have he : width (10*j) = B j := rfl
  have hn := hw.left
  have hb := (sizes hj).2.trans hw.low
  have hr := hw.right
  refine ⟨by rw [he];omega,block_upper h hw hj hc (by omega) (by rw [he];omega),?_,?_,?_⟩
  · rw [he]
    have hd : Slope q o (B j) ≤ Slope q o (4*B j) :=
      Nat.sub_le_sub_right (h.gap_mono (by omega)) _
    exact (hd.trans hw.drift).trans (Nat.mul_le_mul_right _ (by unfold limit;omega))
  · intro u hu
    exact mem_range.mp (mem_filter.mp (hx hu)).1
  · intro u hu
    have hm : Calm q (o+u) (limit C) (2*B j) := (mem_filter.mp (hx hu)).2.2.2
    exact fun a ha => hm _ (by rw [he] at ha;omega)

theorem width_ge (hj : 1200 ≤ j) (ha : j/10 ≤ a) : j ≤ width a := by
  refine (tiny_large hj).trans ?_
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) ha).trans Nat.lt_two_pow_self.le

theorem short (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (j/10) (limit C) (exponent K)) :
    Short q o C (plan j) := by
  intro u hu A ha
  let U := allowed (b j) (mask q o C (B j)) u
  let x : Fin (b j) → ℕ := Fin.val
  let y := fun t => Height q (o+u) (x t)
  have hp : Piece q (o+u) (j/10) (limit C) (exponent K) (U.image x) :=
    short_piece h hw hj hc hu
  have hs := sparse_image h hp hj le_rfl hr Fin.val_injective (b j) 1 (by decide)
    (by rw [one_mul];exact le_rfl) (by rw [one_mul];exact small_factor hj)
  have hh := fun (t : Fin (b j)) (ht : t ∈ U) =>
    bit_bounds h hp (hH.trans (width_ge hj le_rfl)) (mem_image_of_mem x ht)
  have hl : #U ≤ b j := U.card_le_univ.trans_eq (Fintype.card_fin _)
  exact sieve' (small_fit (A := A) hj ha) U x y (fun t ht => (hh t ht).1)
    (fun t ht => (hh t ht).2) hl hs

theorem long_points (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (10*j) (limit C) (exponent K))
    {X : Finset ℕ} (hx : X ⊆ centers q o C (plan j)) (hl : B j ≤ L j*#X)
    (ha : ∀ p ∈ S j, #(A p) ≤ e j) :
    10^9*pairs X (S j) (fun u p => point q o p u ∈ A p) ≤ #X*#(S j) := by
  have hp := long_piece h hw hj hc hx
  have hp' : Piece q o (10*j) (limit C) (exponent K) (X.image id) := by
    rw [image_id]
    exact hp
  have hs := sparse_image h hp' hj (by omega) hr Function.injective_id (#X) (L j)
    (by unfold L;positivity) hl (large_factor hj)
  have hh := fun t (ht : t ∈ X) =>
    bit_bounds h hp (hH.trans (width_ge hj (by omega))) ht
  rw [pairs_rows]
  convert sieve (large_fit hj ha) X id (Height q o) (fun t ht => (hh t ht).1)
    (fun t ht => (hh t ht).2) le_rfl hs using 1
  congr 1
  refine sum_congr rfl fun t _ => ?_
  unfold freq
  congr 2

theorem union_bound {X F : Finset ℕ} {f g : ℕ → ℕ → Prop}
    (hf : 10^9*pairs X F f ≤ #X*#F) (hg : 10^9*pairs X F g ≤ #X*#F) :
    1000000*pairs X F (fun u p => f u p ∨ g u p) ≤ #X*#F := by
  have he : pairs X F (fun u p => f u p ∨ g u p) ≤ pairs X F f + pairs X F g := by
    unfold pairs
    rw [← sum_add_distrib]
    refine sum_le_sum fun u _ => ?_
    rw [← sum_add_distrib]
    refine sum_le_sum fun p _ => ?_
    by_cases h : f u p <;> by_cases h' : g u p <;> simp [h,h']
  omega

theorem long (h : Valid q) (hw : Window j K C n o q)
    (hj : 1200 ≤ j) (hc : C ≤ j) (hk : 0 < K) (hk' : K ≤ j) (hH : limit C ≤ j)
    (hr : Restriction (10*j) (limit C) (exponent K)) :
    Long q o C (plan j) := by
  intro X hx hl D A ha
  have hv := slopes h hw hj hk hk' hc (X := X)
    (fun _ hu => mem_range.mp (mem_filter.mp (hx hu)).1) hl D (fun p hp => (ha p hp).1)
  have hp := long_points (A := A) h hw hj hc hH hr hx hl (fun p hh => (ha p hh).2)
  exact union_bound hv hp

theorem target_of_curves (hcurve : CurveBound) : Bounty.Statement := by
  apply target_of_lists
  intro C K hc hk
  have hH : 0 < limit C := by unfold limit;positivity
  have hK : 0 < exponent K := by unfold exponent;positivity
  obtain ⟨a,ha⟩ := eventually_atTop.mp (hcurve _ _ hH hK)
  filter_upwards [eventually_ge_atTop (1200+C+K+limit C+10*a)] with j hj
  intro n o q h hw
  exact ⟨short h hw (by omega) (by omega) (by omega) (ha (j/10) (by omega)),
    long h hw (by omega) (by omega) hk (by omega) (by omega) (ha (10*j) (by omega))⟩

end

end PlaneLists
end Bounty

/-!
# The determinant on a smooth residue class

Clear the divided difference in the second coordinate by multiplying
each row by an integer prime to p. After row subtraction one extracts
a difference in the first coordinate from every remaining row.
-/

namespace Bounty

open Finset Matrix
namespace SmoothDet

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {p : ℕ}

/-- Integer functions assembled from the two coordinates by ring operations. -/
inductive Form (z : ℕ → ℤ) : (ℕ → ℤ) → Prop
  | const (a : ℤ) : Form z (fun _ => a)
  | first : Form z (fun t => (t:ℤ))
  | second : Form z z
  | add {f g : ℕ → ℤ} (hf : Form z f) (hg : Form z g) : Form z (fun t => f t + g t)
  | mul {f g : ℕ → ℤ} (hf : Form z f) (hg : Form z g) : Form z (fun t => f t * g t)

variable {f g : ℕ → ℤ}

theorem Form.neg (hf : Form z f) : Form z (fun t => -f t) := by
  simpa using (Form.const (-1)).mul hf

theorem Form.sub (hf : Form z f) (hg : Form z g) : Form z (fun t => f t - g t) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

theorem Form.pow (hf : Form z f) (m : ℕ) : Form z (fun t => f t ^ m) := by
  induction m with
  | zero => simpa using (Form.const (z := z) 1)
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem Form.sum {α : Type*} (s : Finset α) (F : α → ℕ → ℤ)
    (hf : ∀ a ∈ s, Form z (F a)) : Form z (fun t => ∑ a ∈ s, F a t) := by
  induction s using Finset.induction_on with
  | empty => simpa using (Form.const (z := z) 0)
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (hf a (mem_insert_self _ _)).add (ih (fun b hb => hf _ (mem_insert_of_mem hb)))

/-- The cleared divided difference for the second coordinate. -/
def Local (z : ℕ → ℤ) (p : ℕ) (U : Finset ℕ) :=
  ∀ u ∈ U, ∃ D C : ℕ → ℤ, Form z D ∧ Form z C ∧
    ∀ t ∈ U, (p:ℤ) ∣ (t:ℤ)-u ∧ ¬(p:ℤ) ∣ D t ∧
      D t * (z t - z u) = ((t:ℤ)-u)*C t

theorem divide {u : ℕ} {D C : ℕ → ℤ} (hd : Form z D) (hc : Form z C)
    (he : ∀ t ∈ U, D t * (z t-z u) = ((t:ℤ)-u)*C t)
    (hf : Form z f) :
    ∃ g : ℕ → ℤ, Form z g ∧ ∀ t ∈ U, D t * (f t-f u) = ((t:ℤ)-u)*g t := by
  induction hf with
  | const a => exact ⟨_,Form.const 0,fun t _ => by simp⟩
  | first => exact ⟨D,hd,fun t _ => mul_comm _ _⟩
  | second => exact ⟨C,hc,he⟩
  | @add f g hf hg ih₁ ih₂ =>
    obtain ⟨f',hf',he₁⟩ := ih₁
    obtain ⟨g',hg',he₂⟩ := ih₂
    refine ⟨_,hf'.add hg',fun t ht => ?_⟩
    dsimp
    linear_combination he₁ t ht + he₂ t ht
  | @mul f g hf hg ih₁ ih₂ =>
    obtain ⟨f',hf',he₁⟩ := ih₁
    obtain ⟨g',hg',he₂⟩ := ih₂
    refine ⟨_,(hf'.mul hg).add ((Form.const (f u)).mul hg'),fun t ht => ?_⟩
    dsimp
    linear_combination g t * he₁ t ht + f u * he₂ t ht

def tri : ℕ → ℕ
  | 0 => 0
  | n+1 => n+tri n

/-- The triangular valuation on a smooth residue class follows by
successive row subtractions, without making a choice of a lift. -/
theorem local_dvd (hp : p.Prime) (hl : Local z p U) {n : ℕ} (r : Fin n → ℕ)
    (hr : ∀ i, r i ∈ U) (F : Fin n → ℕ → ℤ) (hf : ∀ j, Form z (F j)) :
    (p:ℤ)^(tri n) ∣ (Matrix.of (fun i j => F j (r i))).det := by
  induction n with
  | zero => simp [tri]
  | succ n ih =>
    let u := r 0
    obtain ⟨D,C,hd,hc,he⟩ := hl u (hr 0)
    choose G hg hq using fun j =>
      divide hd hc (fun t ht => (he t ht).2.2) (hf j)
    let M : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of (fun i j => F j (r i))
    let d := fun i => if i = 0 then (1:ℤ) else D (r i)
    let c := fun i => if i = 0 then (0:ℤ) else D (r i)
    let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ :=
      Matrix.of fun i j => if i = 0 then F j u else ((r i:ℤ)-u)*G j (r i)
    have heq : (∏ i, d i)*M.det = B.det := by
      rw [← det_mul_column]
      refine det_eq_of_forall_row_eq_smul_add_const c 0 (by simp [c]) ?_
      intro i j
      by_cases h : i = 0
      · subst i
        simp [M,B,u,d,c]
      · simp only [of_apply,M,B,d,c,ite_eq_right h,ite_true]
        have hz := hq j (r i) (hr i)
        linear_combination hz
    have hp' := Nat.prime_iff_prime_int.mp hp
    have hu : ¬(p:ℤ) ∣ ∏ i, d i := by
      rw [hp'.dvd_finsetProd_iff]
      rintro ⟨i,_,hh⟩
      unfold d at hh
      split at hh
      · exact hp'.not_dvd_one hh
      · exact (he _ (hr i)).2.1 hh
    change (p:ℤ)^(tri (n+1)) ∣ M.det
    apply hp'.pow_dvd_of_dvd_mul_left _ hu
    rw [heq,det_succ_row_zero]
    refine dvd_sum (fun j _ => dvd_mul_of_dvd_right ?_ _)
    let s := fun i : Fin n => r i.succ
    let v := fun i : Fin n => (s i:ℤ) - u
    let A : Matrix (Fin n) (Fin n) ℤ := Matrix.of (fun i k => G (j.succAbove k) (s i))
    have h₁ : B.submatrix Fin.succ j.succAbove = Matrix.of (fun i k => v i * A i k) := by
      ext i k
      simp [B,v,A,s]
    have hv : (p:ℤ)^n ∣ ∏ i, v i := by
      have hh : (∏ _i : Fin n, (p:ℤ)) ∣ ∏ i, v i :=
        prod_dvd_prod_of_dvd _ _ fun i _ => (he _ (hr i.succ)).1
      simpa only [prod_const,card_univ,Fintype.card_fin] using hh
    rw [h₁,det_mul_column,tri,pow_add]
    exact mul_dvd_mul hv (ih s (fun i => hr i.succ) (fun k => G (j.succAbove k))
      (fun _ => hg _))

end

end SmoothDet
end Bounty

/-!
# Quadratic graphs as polynomial roots

Two relations on five columns force a quadratic graph. Large pieces
on such graphs are controlled by the ordinary root bound over the
polynomial ring over the rationals.
-/

namespace Bounty

open Finset Polynomial
namespace Polys

noncomputable section
open Classical

variable {R : Type*} [CommRing R] {m : ℕ}

def make (c : Fin m → R) : R[X] := ∑ i, C (c i) * X^i.val

theorem make_coeff (c : Fin m → R) (i : Fin m) :
    (make c).coeff i = c i := by
  rw [make,finsetSum_coeff]
  simp only [coeff_C_mul_X_pow,Fin.val_inj]
  exact Fintype.sum_ite_eq _ _

theorem make_zero {c : Fin m → R} (h : make c = 0) (i : Fin m) : c i = 0 := by
  rw [← make_coeff c i,h,coeff_zero]

theorem make_eval (c : Fin m → R) (x : R) :
    (make c).eval x = ∑ i, c i*x^i.val := by
  simp [make,eval_finsetSum]

theorem make_deg [Nontrivial R] (c : Fin m → R) :
    (make c).natDegree ≤ m-1 := by
  refine natDegree_sum_le_of_forall_le _ _ (fun i _ => (natDegree_C_mul_le _ _).trans ?_)
  rw [natDegree_X_pow]
  omega

theorem nat_roots [IsDomain R] [CharZero R] {Q : R[X]} (hq : Q ≠ 0) {U : Finset ℕ}
    (hu : ∀ t ∈ U, Q.eval (t:R) = 0) : #U ≤ Q.natDegree := by
  have he : #U ≤ #Q.roots.toFinset := by
    apply card_le_card_of_injOn (fun t : ℕ => (t:R))
    · intro t ht
      exact Multiset.mem_toFinset.mpr ((mem_roots hq).mpr (hu t ht))
    · exact Nat.cast_injective.injOn
  exact he.trans (Q.roots.toFinset_card_le.trans (card_roots' Q))

theorem nat_zero [IsDomain R] [CharZero R] {Q : R[X]} {U : Finset ℕ}
    (hc : Q.natDegree < #U) (hu : ∀ t ∈ U, Q.eval (t:R) = 0) : Q = 0 :=
  by_contra fun h => hc.not_ge (nat_roots h hu)

theorem four {U : Finset ℕ} (hu : 5 ≤ #U) {a b c d e : ℤ}
    (h : ∀ t ∈ U, a + b*t + c*(t:ℤ)^2 + d*(t:ℤ)^3 + e*(t:ℤ)^4 = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0 := by
  let v : Fin 5 → ℤ := ![a,b,c,d,e]
  have hz : make v = 0 := by
    apply nat_zero (U := U) (lt_of_le_of_lt (make_deg v) hu)
    intro t ht
    rw [make_eval]
    simp [Fin.sum_univ_succ,v]
    linear_combination h t ht
  exact ⟨make_zero hz 0,make_zero hz 1,make_zero hz 2,make_zero hz 3,make_zero hz 4⟩

def quad (a b c : ℚ) : ℚ[X] := make ![a,b,c]

theorem quad_deg (a b c : ℚ) : (quad a b c).natDegree ≤ 2 := make_deg _

theorem quad_eval (a b c t : ℚ) : (quad a b c).eval t = a+b*t+c*t^2 := by
  simp [quad,make_eval,Fin.sum_univ_succ]
  ring

def graph (P : ℚ[X]) (z : ℕ → ℤ) (t : ℕ) := P.eval (t:ℚ) = z t

/-- Eliminate z from a cubic-graph relation and another relation linear
in z with a linear leading coefficient. -/
theorem eliminate {U : Finset ℕ} (hu : 5 ≤ #U) (z : ℕ → ℤ)
    {a b c d e A B C D E : ℤ}
    (h : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0))
    (g : ¬(A = 0 ∧ B = 0 ∧ C = 0 ∧ D = 0 ∧ E = 0))
    (hh : ∀ t ∈ U, a+b*t+c*(t:ℤ)^2+d*z t+e*(t:ℤ)^3 = 0)
    (hg : ∀ t ∈ U, A+B*t+C*(t:ℤ)^2+D*z t+E*((t:ℤ)*z t) = 0) :
    ∃ P : ℚ[X], P.natDegree ≤ 2 ∧ ∀ t ∈ U, graph P z t := by
  have hd : d ≠ 0 := by
    intro hd
    obtain ⟨ha,hb,hc,he,_⟩ := four hu (a := a) (b := b) (c := c) (d := e) (e := 0)
      (fun t ht => by simpa [hd] using hh t ht)
    exact h ⟨ha,hb,hc,hd,he⟩
  have he : e = 0 := by
    by_contra he
    obtain ⟨ha,hb,hc,hh₃,hh₄⟩ := four hu (a := D*a-d*A) (b := D*b+E*a-d*B)
      (c := D*c+E*b-d*C) (d := D*e+E*c) (e := E*e) (fun t ht => by
        linear_combination (D+E*(t:ℤ))*hh t ht - d*hg t ht)
    have hE := (mul_eq_zero.mp hh₄).resolve_right he
    rw [hE,zero_mul,add_zero] at hh₃
    have hD := (mul_eq_zero.mp hh₃).resolve_right he
    simp only [hE,hD,zero_mul,zero_add,zero_sub,neg_eq_zero,mul_eq_zero,hd,false_or] at ha hb hc
    exact g ⟨ha,hb,hc,hD,hE⟩
  refine ⟨quad (-a/d) (-b/d) (-c/d),quad_deg _ _ _,fun t ht => ?_⟩
  unfold graph
  rw [quad_eval]
  have hd' : (d:ℚ) ≠ 0 := by exact_mod_cast hd
  have hq : (a:ℚ)+b*t+c*(t:ℚ)^2+d*z t = 0 := by
    have ht' := hh t ht
    rw [he,zero_mul,add_zero] at ht'
    exact_mod_cast ht'
  field_simp
  linear_combination -hq

def nested (c : Fin m × Fin m → ℤ) : Polynomial (ℚ[X]) :=
  make (fun j => make (fun i => (c (i,j):ℚ)))

theorem nested_ne {c : Fin m × Fin m → ℤ} (hc : c ≠ 0) : nested c ≠ 0 := by
  intro he
  apply hc
  ext ⟨i,j⟩
  have h : (c (i,j):ℚ) = 0 := make_zero (make_zero he j) i
  exact_mod_cast h

theorem nested_deg (c : Fin m × Fin m → ℤ) (P : ℚ[X]) (hp : P.natDegree ≤ 2) :
    ((nested c).eval P).natDegree ≤ 3*m := by
  rw [nested,make_eval]
  apply natDegree_sum_le_of_forall_le
  intro i _
  refine natDegree_mul_le.trans (le_trans
    (Nat.add_le_add (make_deg _) (natDegree_pow_le.trans (Nat.mul_le_mul_left _ hp))) ?_)
  omega

theorem nested_eval (c : Fin m × Fin m → ℤ) (P : ℚ[X]) (z : ℕ → ℤ) (t : ℕ)
    (ht : graph P z t) (he : ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0) :
    ((nested c).eval P).eval (t:ℚ) = 0 := by
  have h : ∑ s, (c s:ℚ) * ((t:ℚ)^s.1.val * (z t:ℚ)^s.2.val) = 0 := by
    exact_mod_cast he
  unfold graph at ht
  rw [nested,make_eval,eval_finsetSum]
  rw [Fintype.sum_prod_type,sum_comm] at h
  refine Eq.trans ?_ h
  refine sum_congr rfl fun j _ => ?_
  rw [eval_mul,eval_pow,ht,make_eval,sum_mul]
  exact sum_congr rfl fun _ _ => mul_assoc _ _ _

def graphs (c : Fin m × Fin m → ℤ) :=
  {P ∈ (nested c).roots.toFinset | P.natDegree ≤ 2}

theorem graphs_card (c : Fin m × Fin m → ℤ) : #(graphs c) ≤ m :=
  (card_filter_le _ _).trans ((Multiset.toFinset_card_le _).trans
    ((card_roots' _).trans ((make_deg _).trans (Nat.sub_le _ _))))

theorem mem_graphs {c : Fin m × Fin m → ℤ} (hc : c ≠ 0) {U : Finset ℕ} (hu : 3*m < #U)
    (P : ℚ[X]) (hp : P.natDegree ≤ 2) (z : ℕ → ℤ)
    (ht : ∀ t ∈ U, graph P z t)
    (he : ∀ t ∈ U, ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0) :
    P ∈ graphs c := by
  refine mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots (nested_ne hc)).mpr ?_),hp⟩
  exact nat_zero (U := U) ((nested_deg c P hp).trans_lt hu)
    (fun t h => nested_eval c P z t (ht t h) (he t h))

end

end Polys
end Bounty

/-!
# Two determinants on five points

The two fifth columns are X³ and XZ. Both determinants vanish by
size and divisibility. The resulting relations force each large smooth
residue class onto one of the global quadratic graphs.
-/

namespace Bounty

open Finset Matrix SmoothDet Polys IntegralDet RankTest
namespace Cells

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {p W : ℕ}

def five (z : ℕ → ℤ) (k : Bool) (t : ℕ) : Fin 5 → ℤ :=
  ![1,t,(t:ℤ)^2,z t,if k then (t:ℤ)*z t else (t:ℤ)^3]

def size (W : ℕ) : Fin 5 → ℕ := ![1,W,W^2,W^2,W^3]

theorem five_form (z : ℕ → ℤ) (k : Bool) (j : Fin 5) :
    Form z (fun t => five z k t j) := by
  fin_cases j
  · exact Form.const 1
  · exact Form.first
  · exact (Form.first (z := z)).pow 2
  · exact Form.second
  · cases k
    · exact (Form.first (z := z)).pow 3
    · exact (Form.first (z := z)).mul Form.second

theorem five_small {t : ℕ} (ht : t ≤ W) (hz : (z t).natAbs ≤ W^2)
    (k : Bool) (j : Fin 5) : (five z k t j).natAbs ≤ size W j := by
  fin_cases j
  · exact le_rfl
  · exact ht
  · simpa [five,size,Int.natAbs_pow] using Nat.pow_le_pow_left ht 2
  · exact hz
  · cases k
    · simpa [five,size,Int.natAbs_pow] using Nat.pow_le_pow_left ht 3
    · simpa [five,size,Int.natAbs_mul,pow_succ' W 2] using Nat.mul_le_mul ht hz

theorem vol (W : ℕ) : (Fintype.card (Fin 5)).factorial * ∏ j, size W j = 120*W^8 := by
  simp [size,Fin.prod_univ_succ, Nat.factorial]
  ring

theorem relation (hp : p.Prime) (hl : Local z p U)
    (hw : 0 < W) (hb : 120*W^8 < p^10) (hx : ∀ t ∈ U, t ≤ W)
    (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2) (k : Bool) :
    ∃ a b c d e : ℤ, ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0 ∧ e = 0) ∧
    ∀ t ∈ U, a+b*t+c*(t:ℤ)^2+d*z t+e*(if k then (t:ℤ)*z t else (t:ℤ)^3) = 0 := by
  have hpos : ∀ j, 0 < size W j := by
    intro j
    fin_cases j <;> simp [size,hw]
  rcases selection U (five z k) (size W) hpos (fun t ht => five_small (hx t ht) (hz t ht) k)
    with ⟨f,hf,hd⟩ | ⟨c,hc,_,he⟩
  · have hv : p^10 ∣ (Matrix.of (fun i => five z k (f i))).det.natAbs := by
      have hv' := Int.natAbs_dvd_natAbs.mpr
        (local_dvd hp hl f hf (fun j t => five z k t j) (five_form z k))
      simpa only [Int.natAbs_pow,Int.natAbs_natCast,show tri 5 = 10 from rfl] using hv'
    have hu := det_bound (Matrix.of (fun i => five z k (f i))) (size W)
      (fun i j => five_small (hx _ (hf i)) (hz _ (hf i)) k j)
    rw [vol] at hu
    exact (hb.not_ge ((Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hv).trans hu)).elim
  · refine ⟨c 0,c 1,c 2,c 3,c 4,?_,?_⟩
    · rintro ⟨h₀,h₁,h₂,h₃,h₄⟩
      apply hc
      ext i
      fin_cases i <;> assumption
    · intro t ht
      have ht' := he t ht
      simp [five,Fin.sum_univ_succ] at ht'
      simpa only [add_assoc,mul_ite] using ht'

theorem local_graph (hp : p.Prime) (hl : Local z p U)
    (hw : 0 < W) (hb : 120*W^8 < p^10) (hx : ∀ t ∈ U, t ≤ W)
    (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2) (hu : 5 ≤ #U) :
    ∃ P : Polynomial ℚ, P.natDegree ≤ 2 ∧ ∀ t ∈ U, graph P z t := by
  obtain ⟨_,_,_,_,_,h,hh⟩ := relation hp hl hw hb hx hz false
  obtain ⟨_,_,_,_,_,g,hg⟩ := relation hp hl hw hb hx hz true
  exact eliminate hu z h g hh hg

def onGraph {m : ℕ} (c : Grid m → ℤ) (z : ℕ → ℤ) (t : ℕ) :=
  ∃ P ∈ graphs c, graph P z t

theorem local_card {m : ℕ} {c : Grid m → ℤ} (hc : c ≠ 0)
    (hp : p.Prime) (hl : Local z p U)
    (hw : 0 < W) (hb : 120*W^8 < p^10) (hx : ∀ t ∈ U, t ≤ W)
    (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2)
    (he : ∀ t ∈ U, ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0)
    (ho : ∀ t ∈ U, ¬onGraph c z t) :
    (Finset.card U) ≤ 3*m+4 := by
  by_contra! hbig
  obtain ⟨P,hp',ht⟩ := local_graph hp hl hw hb hx hz (by omega)
  have hP := mem_graphs hc (by omega : 3*m < #U) P hp' z ht he
  obtain ⟨t,hu⟩ := card_pos.mp (show 0 < #U by omega)
  exact ho t hu ⟨P,hP,ht t hu⟩

end

end Cells
end Bounty

/-!
# Recovering a smooth equation by differentiation

Discard the first coordinates at which every coefficient is zero.
For every remaining point choose the derivative immediately before
the first nonzero derivative. A prime preserving that nonvanishing
makes the divided difference usable on the entire residue class.
-/

namespace Bounty

open Finset SmoothDet Polys IntegralDet
namespace Jets

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {p m k : ℕ}

def coeff (c : Grid m → ℤ) (x : ℤ) (j : Fin m) :=
  ∑ i : Fin m, c (i,j) * x^i.val

def jet (c : Grid m → ℤ) (k : ℕ) (x y : ℤ) : ℤ :=
  ∑ j : Fin m, coeff c x j * (j.val.descFactorial k : ℤ)*y^(j.val-k)

variable {c : Grid m → ℤ}

theorem jet_zero (c : Grid m → ℤ) (x y : ℤ) :
    jet c 0 x y = ∑ s, c s * (x^s.1.val * y^s.2.val) := by
  simp only [jet,coeff,Nat.descFactorial_zero,Nat.sub_zero,Nat.cast_one,mul_one,
    Fintype.sum_prod_type,sum_mul,mul_assoc]
  exact sum_comm

/-- Pick the first order with nonzero derivative. Its predecessor
has a simple root in the second variable. -/
theorem pick_jet {x y : ℤ} (hx : ∃ j, coeff c x j ≠ 0)
    (he : jet c 0 x y = 0) :
    ∃ k < m, jet c k x y = 0 ∧ jet c (k+1) x y ≠ 0 := by
  let S := {j ∈ (univ : Finset (Fin m)) | coeff c x j ≠ 0}
  have hs : S.Nonempty := by
    obtain ⟨j,hj⟩ := hx
    exact ⟨j,mem_filter.mpr ⟨mem_univ _,hj⟩⟩
  let a := S.max' hs
  have ha : coeff c x a ≠ 0 := (mem_filter.mp (S.max'_mem hs)).2
  have hb : jet c a.val x y ≠ 0 := by
    rw [jet,sum_eq_single a]
    · rw [Nat.descFactorial_self,Nat.sub_self,pow_zero,mul_one]
      exact mul_ne_zero ha (by exact_mod_cast (Nat.factorial_pos _).ne')
    · intro j _ hj
      by_cases hh : coeff c x j = 0
      · rw [hh,zero_mul,zero_mul]
      · have hle : j ≤ a := S.le_max' _ (mem_filter.mpr ⟨mem_univ _,hh⟩)
        have hlt : j.val < a.val := lt_of_le_of_ne hle (fun h => hj (Fin.ext h))
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hlt,Nat.cast_zero,mul_zero,zero_mul]
    · exact fun h => False.elim (h (mem_univ _))
  have H : ∃ b, jet c b x y ≠ 0 := ⟨_,hb⟩
  have h₁ := Nat.find_spec H
  have h₂ := Nat.find_min' H hb
  have h₃ : Nat.find H ≠ 0 := fun h => h₁ (h ▸ he)
  exact ⟨Nat.find H-1,by omega,not_ne_iff.mp (Nat.find_min H (by omega)),by
    rw [Nat.sub_add_cancel (by omega)]
    exact h₁⟩

theorem coeff_bad {X : Finset ℕ} (hc : c ≠ 0)
    (hx : ∀ t ∈ X, ∀ j, coeff c t j = 0) : #X ≤ m := by
  obtain ⟨⟨i,j⟩,hij⟩ := Function.ne_iff.mp hc
  let v : Fin m → ℤ := fun i => c (i,j)
  have hv : make v ≠ 0 := fun h => hij (make_zero h i)
  have he : ∀ t ∈ X, (make v).eval (t:ℤ) = 0 := by
    intro t ht
    rw [make_eval]
    exact hx _ ht j
  exact (nat_roots hv he).trans ((make_deg v).trans (Nat.sub_le _ _))

def diff (x u : ℤ) (r : ℕ) := ∑ i ∈ range r, x^i * u^(r-1-i)

theorem diff_form {f : ℕ → ℤ} (hf : Form z f) (u : ℤ) (r : ℕ) :
    Form z (fun t => diff (f t) u r) :=
  Form.sum (range r) (fun i t => f t ^ i * u^(r-1-i))
    (fun i _ => (hf.pow i).mul (Form.const _))

def dx (c : Grid m → ℤ) (k : ℕ) (x u v : ℤ) :=
  ∑ j : Fin m, (∑ i : Fin m, c (i,j) * diff x u i.val) *
    (j.val.descFactorial k:ℤ) * v^(j.val-k)

def dy (c : Grid m → ℤ) (k : ℕ) (x y v : ℤ) :=
  ∑ j : Fin m, coeff c x j * (j.val.descFactorial k:ℤ) * diff y v (j.val-k)

theorem forms (c : Grid m → ℤ) (k : ℕ) (u v : ℤ) (z : ℕ → ℤ) :
    Form z (fun t => dx c k t u v) ∧ Form z (fun t => dy c k t (z t) v) := by
  constructor
  · unfold dx
    refine Form.sum univ (fun j t => (∑ i : Fin m, c (i,j) * diff t u i.val) *
      (j.val.descFactorial k:ℤ) * v^(j.val-k)) (fun j _ => ?_)
    exact ((Form.sum univ (fun i t => c (i,j) * diff t u i.val)
      (fun i _ => (Form.const _).mul (diff_form Form.first u i.val))).mul
        (Form.const _)).mul (Form.const _)
  · unfold dy
    refine Form.sum univ (fun j t => coeff c t j * (j.val.descFactorial k:ℤ) *
      diff (z t) v (j.val-k)) (fun j _ => ?_)
    exact ((Form.sum univ (fun i t => c (i,j) * (t:ℤ)^i.val)
      (fun i _ => (Form.const _).mul (Form.first.pow i.val))).mul
        (Form.const _)).mul (diff_form Form.second _ _)

theorem factor_x (c : Grid m → ℤ) (k : ℕ) (x u v : ℤ) :
    (x-u)*dx c k x u v = jet c k x v - jet c k u v := by
  rw [dx,mul_sum,jet,jet,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [← sub_mul,← sub_mul,← mul_assoc,← mul_assoc,coeff,coeff,
    mul_sum,← sum_sub_distrib]
  congr 2
  refine sum_congr rfl fun i _ => ?_
  rw [diff,← mul_sub,← geom_sum₂_mul]
  ring

theorem factor_y (c : Grid m → ℤ) (k : ℕ) (x y v : ℤ) :
    dy c k x y v * (y-v) = jet c k x y - jet c k x v := by
  rw [dy,sum_mul,jet,jet,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_assoc _ (diff _ _ _),diff,geom_sum₂_mul,mul_sub]

theorem dy_self (c : Grid m → ℤ) (k : ℕ) (x y : ℤ) :
    dy c k x y y = jet c (k+1) x y := by
  rw [dy,jet]
  refine sum_congr rfl fun j _ => ?_
  rw [diff,geom_sum₂_self,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub]
  ring

theorem dy_mod {x y v : ℤ} (h : (y:ZMod p) = v) :
    (dy c k x y v : ZMod p) = jet c (k+1) x y := by
  rw [← dy_self]
  simp only [dy,diff,Int.cast_sum,Int.cast_mul,Int.cast_pow,h]

theorem local_of_jet (he : ∀ t ∈ U, jet c k t (z t) = 0)
    (hd : ∀ t ∈ U, (jet c (k+1) t (z t) : ZMod p) ≠ 0)
    (hm : ∀ t ∈ U, ∀ u ∈ U, (t:ZMod p) = u ∧ (z t:ZMod p) = z u) :
    Local z p U := by
  intro u hu
  obtain ⟨hx,hy⟩ := forms c k u (z u) z
  refine ⟨_,_,hy,hx.neg,fun t ht => ?_⟩
  obtain ⟨h₁,h₂⟩ := hm t ht u hu
  refine ⟨?_,?_,?_⟩
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,Int.cast_sub,Int.cast_natCast,Int.cast_natCast,h₁,sub_self]
  · rw [← ZMod.intCast_zmod_eq_zero_iff_dvd,dy_mod h₂]
    exact hd t ht
  · rw [factor_y,mul_neg,factor_x,he t ht,he u hu]
    ring

def polyAt (c : Grid m → ℤ) (k : ℕ) (x : ZMod p) : Polynomial (ZMod p) :=
  ∑ j : Fin m, Polynomial.C ((∑ i : Fin m, (c (i,j):ZMod p) * x^i.val) *
    (j.val.descFactorial k : ZMod p)) * Polynomial.X^(j.val-k)

theorem poly_eval (c : Grid m → ℤ) (p k : ℕ) (x y : ℤ) :
    (polyAt c k (x:ZMod p)).eval (y:ZMod p) = jet c k x y := by
  simp [polyAt,Polynomial.eval_finsetSum,jet,coeff]

theorem poly_degree [Fact p.Prime] (c : Grid m → ℤ) (k : ℕ) (x : ZMod p) :
    (polyAt c k x).natDegree ≤ m := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ =>
    (Polynomial.natDegree_C_mul_le _ _).trans ?_)
  rw [Polynomial.natDegree_X_pow]
  omega

theorem derivative (c : Grid m → ℤ) (k : ℕ) (x : ZMod p) :
    Polynomial.derivative (polyAt c k x) = polyAt c (k+1) x := by
  rw [polyAt,polyAt,Polynomial.derivative_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Polynomial.derivative_C_mul_X_pow,Nat.descFactorial_succ,Nat.cast_mul,Nat.sub_sub,
    mul_assoc,mul_comm (_:ZMod p) (↑(j.val-k):ZMod p)]

theorem fiber_bound {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {f : α → β} (hf : ∀ a ∈ s, f a ∈ t) {M : ℕ}
    (hb : ∀ b ∈ t, #{a ∈ s | f a = b} ≤ M) : #s ≤ #t*M := by
  have hs := sum_card_fiberwise_eq_card_filter s t f
  rw [filter_true_of_mem hf] at hs
  rw [← hs,← smul_eq_mul,← sum_const]
  exact sum_le_sum hb

theorem residue_bound [Fact p.Prime] {s : Finset ℕ}
    (he : ∀ t ∈ s, jet c k t (z t) = 0)
    (hd : ∀ t ∈ s, (jet c (k+1) t (z t) : ZMod p) ≠ 0)
    {M : ℕ} (hb : ∀ U ⊆ s, Local z p U → #U ≤ M) :
    (Finset.card s) ≤ p*(m*M) := by
  have hh : #(univ : Finset (ZMod p)) = p := by rw [card_univ,ZMod.card]
  conv_rhs => lhs; rw [← hh]
  refine fiber_bound (f := fun t : ℕ => (t : ZMod p)) (fun _ _ => mem_univ _) ?_
  intro x _
  let S : Finset ℕ := s.filter (fun t : ℕ => (t:ZMod p) = x)
  let Q := polyAt c k x
  have hroots (t : ℕ) (ht : t ∈ S) : (z t:ZMod p) ∈ Q.roots.toFinset := by
    obtain ⟨ht',hv⟩ := mem_filter.mp ht
    have hv' : (↑(t:ℤ) : ZMod p) = x := by rw [Int.cast_natCast];exact hv
    have hn : Q ≠ 0 := by
      intro hz
      specialize hd t ht'
      apply hd
      rw [← poly_eval,hv',← derivative]
      change (Polynomial.derivative Q).eval _ = _
      rw [hz,Polynomial.derivative_zero,Polynomial.eval_zero]
    refine Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hn).mpr ?_)
    change Q.eval (z t:ZMod p) = _
    rw [show Q = polyAt c k (↑(t:ℤ):ZMod p) by rw [hv'],poly_eval,he t ht',Int.cast_zero]
  apply le_trans (b := #Q.roots.toFinset * M)
  · refine fiber_bound (f := fun t => (z t:ZMod p)) hroots ?_
    intro y _
    let U := {t ∈ S | (z t:ZMod p) = y}
    have hu : U ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
    apply hb U hu
    apply local_of_jet (c := c) (k := k) (fun t ht => he t (hu ht))
      (fun t ht => hd t (hu ht))
    intro t ht u hu'
    obtain ⟨ht₀,ht₁⟩ := mem_filter.mp ht
    obtain ⟨hu₀,hu₁⟩ := mem_filter.mp hu'
    exact ⟨(mem_filter.mp ht₀).2.trans (mem_filter.mp hu₀).2.symm,ht₁.trans hu₁.symm⟩
  · exact Nat.mul_le_mul_right _ (Q.roots.toFinset_card_le.trans
      ((Polynomial.card_roots' _).trans (poly_degree _ _ _)))

theorem jet_size {x y : ℤ} {B Z : ℕ} (hb : ∀ s, (c s).natAbs ≤ B)
    (hx : x.natAbs ≤ Z) (hy : y.natAbs ≤ Z) (hm : m ≤ Z) (hk : k ≤ m) (hz : 0 < Z) :
    (jet c k x y).natAbs ≤ m*(m*(B*Z^m)*Z^m*Z^m) := by
  have ha (j : Fin m) : (coeff c x j).natAbs ≤ m*(B*Z^m) := by
    unfold coeff
    refine (Int.natAbs_sum_le _ _).trans (le_trans
      (b := ∑ _i : Fin m, B*Z^m) (sum_le_sum ?_) (by simp))
    intro i _
    rw [Int.natAbs_mul,Int.natAbs_pow]
    exact Nat.mul_le_mul (hb _) ((Nat.pow_le_pow_left hx _).trans
      (Nat.pow_le_pow_right hz i.isLt.le))
  unfold jet
  refine (Int.natAbs_sum_le _ _).trans (le_trans
    (b := ∑ _j : Fin m, m*(B*Z^m)*Z^m*Z^m) (sum_le_sum ?_) (by simp))
  intro j _
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_le_mul (Nat.mul_le_mul (ha j) ((Nat.descFactorial_le_pow _ _).trans
    ((Nat.pow_le_pow_left (j.isLt.le.trans hm) _).trans (Nat.pow_le_pow_right hz hk))))
    ((Nat.pow_le_pow_left hy _).trans (Nat.pow_le_pow_right hz (by omega)))

def jetBits (m T : ℕ) := (2+2*T)*m*m^2 + 3*T*m + 2*T

theorem jet_height {x y : ℤ} {T : ℕ}
    (hb : ∀ s, (c s).natAbs ≤ RankTest.heightMax m T)
    (hx : x.natAbs ≤ 2^T) (hy : y.natAbs ≤ 2^T) (hm : m ≤ 2^T) (hk : k ≤ m) :
    (jet c k x y).natAbs ≤ 2^(jetBits m T) := by
  refine (jet_size hb hx hy hm hk (by positivity)).trans ?_
  refine (Nat.mul_le_mul hm (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm)))).trans ?_
  rw [RankTest.heightMax,← pow_mul,← pow_add,← pow_add,← pow_add,← pow_add,← pow_add]
  apply Nat.pow_le_pow_right (by decide)
  unfold jetBits
  exact le_of_eq (by ring)

end

end Jets
end Bounty

/-!
# Covering integer points by quadratic graphs

A small set of primes suffices for the derivative tests. Off the
quadratic graphs, count by order of differentiation, prime, and
smooth residue class. The result requires no irreducibility hypothesis.
-/

namespace Bounty

open Finset SmoothDet Polys IntegralDet RankTest Jets Cells ConvexPrimes Bounty.Cycle
namespace CurveCover

noncomputable section
open Classical

variable {z : ℕ → ℤ} {U : Finset ℕ} {m T W Y : ℕ} {F : Finset ℕ}
  {c : Grid m → ℤ}

theorem cover_bound {α β : Type*} {s : Finset α} {t : Finset β} {M : ℕ}
    (P : α → β → Prop) (hc : ∀ a ∈ s, ∃ b ∈ t, P a b)
    (hb : ∀ b ∈ t, ∀ V ⊆ s, (∀ a ∈ V, P a b) → #V ≤ M) :
    (Finset.card s) ≤ #t*M := by
  have hs : s ⊆ t.biUnion (fun b => s.filter (fun a => P a b)) := by
    intro a ha
    obtain ⟨b,hb',he⟩ := hc a ha
    exact mem_biUnion.mpr ⟨b,hb',mem_filter.mpr ⟨ha,he⟩⟩
  refine (card_le_card hs).trans (card_biUnion_le.trans ?_)
  rw [← smul_eq_mul,← sum_const]
  exact sum_le_sum fun b hb' => hb b hb' _ (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)

theorem some_prime (hf : primes F) (hs : T < #F) {a : ℤ} (ha : a ≠ 0)
    (hm : a.natAbs ≤ 2^T) : ∃ p ∈ F, (a:ZMod p) ≠ 0 := by
  by_contra! h
  have he : ∀ p ∈ F, (a.natAbs:ZMod p) = ((0:ℕ):ZMod p) := by
    intro p hp
    rw [ZMod.natCast_eq_natCast_iff,Nat.modEq_zero_iff_dvd]
    have ht := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (h _ hp))
    simpa only [Int.natAbs_natCast] using ht
  have hx := Collisions.separate hf hm (Nat.zero_le _) (Int.natAbs_pos.mpr ha).ne'
  rw [filter_true_of_mem he] at hx
  omega

def vanishes (c : Grid m → ℤ) (z : ℕ → ℤ) (t : ℕ) :=
  ∑ s, c s * ((t:ℤ)^s.1.val * z t ^ s.2.val) = 0

def good (c : Grid m → ℤ) (z : ℕ → ℤ) (t : ℕ) (a : ℕ × ℕ) :=
  jet c a.1 t (z t) = 0 ∧ (jet c (a.1+1) t (z t) : ZMod a.2) ≠ 0

theorem off_graph (hc : c ≠ 0) (hf : primes F) (hs : jetBits m T < #F)
    (hw : 0 < W) (hb : ∀ p ∈ F, 120*W^8 < p^10) (hp : ∀ p ∈ F, p ≤ Y)
    (hx : ∀ t ∈ U, t ≤ W) (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2)
    (hu : ∀ t ∈ U, t ≤ 2^T ∧ (z t).natAbs ≤ 2^T)
    (hm : m ≤ 2^T) (hh : ∀ s, (c s).natAbs ≤ heightMax m T)
    (he : ∀ t ∈ U, vanishes c z t) (ho : ∀ t ∈ U, ¬onGraph c z t) :
    (Finset.card U) ≤ m + m * #F * (Y * (m*(3*m+4))) := by
  let h := fun t : ℕ => ∀ j, Jets.coeff c t j = 0
  rw [← card_filter_add_card_filter_not h]
  apply Nat.add_le_add (coeff_bad hc (fun _ ht => (mem_filter.mp ht).2))
  let V := U.filter fun t => ¬h t
  have hv : V ⊆ U := filter_subset _ _
  have hend : #(range m ×ˢ F) = m * #F := by rw [card_product,card_range]
  rw [← hend]
  apply cover_bound (good c z)
  · intro t ht
    have ht' := hv ht
    have hn : ∃ j, Jets.coeff c t j ≠ 0 := not_forall.mp (mem_filter.mp ht).2
    obtain ⟨k,hk,h₁,h₂⟩ := pick_jet (y := z t) hn (by rw [jet_zero];exact he _ ht')
    have hx' : (t:ℤ).natAbs ≤ 2^T := (hu t ht').1
    obtain ⟨p,hp',hd⟩ := some_prime hf hs h₂ (jet_height hh hx' (hu t ht').2 hm hk)
    exact ⟨(k,p),mem_product.mpr ⟨mem_range.mpr hk,hp'⟩,h₁,hd⟩
  · rintro ⟨k,p⟩ hkp S hS hg
    have hp' : p ∈ F := (mem_product.mp hkp).2
    let _ : Fact p.Prime := ⟨hf _ hp'⟩
    refine le_trans (residue_bound (c := c) (k := k) (z := z) (p := p)
      (fun _ ht => (hg _ ht).1) (fun _ ht => (hg _ ht).2) ?_)
      (Nat.mul_le_mul_right _ (hp _ hp'))
    intro X hX hl
    have hi := hX.trans (hS.trans hv)
    exact local_card hc (hf _ hp') hl hw (hb p hp') (fun t ht => hx t (hi ht))
      (fun t ht => hz t (hi ht)) (fun t ht => he t (hi ht)) (fun t ht => ho t (hi ht))

def residueCost (m T Y : ℕ) := m + m * (jetBits m T+1) * (Y * (m*(3*m+4)))

theorem algebraic_cover {G : ℕ} (hc : c ≠ 0) (hf : primes F) (hs : jetBits m T < #F)
    (hw : 0 < W) (hb : ∀ p ∈ F, 120*W^8 < p^10) (hp : ∀ p ∈ F, p ≤ Y)
    (hx : ∀ t ∈ U, t ≤ W) (hz : ∀ t ∈ U, (z t).natAbs ≤ W^2)
    (hu : ∀ t ∈ U, t ≤ 2^T ∧ (z t).natAbs ≤ 2^T)
    (hm : m ≤ 2^T) (hh : ∀ s, (c s).natAbs ≤ heightMax m T)
    (he : ∀ t ∈ U, vanishes c z t)
    (hg : ∀ (P : Polynomial ℚ), P.natDegree ≤ 2 →
      ∀ V ⊆ U, (∀ t ∈ V, graph P z t) → #V ≤ G) :
    (Finset.card U) ≤ m*G + residueCost m T Y := by
  obtain ⟨A,ha,hcard⟩ := exists_subset_card_eq (show jetBits m T + 1 ≤ #F from hs)
  rw [← card_filter_add_card_filter_not (onGraph c z)]
  apply Nat.add_le_add
  · refine le_trans ?_ (Nat.mul_le_mul_right G (graphs_card c))
    apply cover_bound (fun t P => graph P z t)
    · exact fun _ ht => (mem_filter.mp ht).2
    · exact fun P hP V hv => hg P (mem_filter.mp hP).2 V (hv.trans (filter_subset _ _))
  · let V := U.filter (fun t => ¬onGraph c z t)
    have hv : V ⊆ U := filter_subset _ _
    unfold residueCost
    rw [← hcard]
    exact off_graph hc (fun p h => hf p (ha h)) (by omega) hw
      (fun p h => hb p (ha h)) (fun p h => hp p (ha h)) (fun t h => hx t (hv h))
      (fun t h => hz t (hv h)) (fun t h => hu t (hv h)) hm hh (fun t h => he t (hv h))
      (fun t h => (mem_filter.mp h).2)

theorem cost_estimates {P : ℕ} (hp : 16 ≤ P) (hm : m ≤ P) (ht : T ≤ P) (hy : 0 < Y) :
    jetBits m T + 1 ≤ P^6 ∧ residueCost m T Y ≤ P^11 * Y := by
  have hpos : 1 ≤ P := by omega
  have hjet : jetBits m T + 1 ≤ P^6 := by
    have he : jetBits m T + 1 ≤ jetBits P P + 1 := by unfold jetBits;gcongr
    refine he.trans ?_
    unfold jetBits
    have h₁ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 1 ≤ 4)
    have h₂ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 2 ≤ 4)
    have h₃ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 3 ≤ 4)
    have h₄ := Nat.pow_le_pow_right (by omega : 0 < P) (by decide : 5 ≤ 6)
    linarith only [h₁,h₂,h₃,h₄,hpos,Nat.mul_le_mul_right (P^4) hp]
  refine ⟨hjet,?_⟩
  have he : residueCost m T Y ≤ P + P * P^6 * (Y * (P*(3*P+4))) := by
    unfold residueCost
    gcongr
  refine he.trans ?_
  have h₁ : P ≤ P^8*Y := (Nat.le_self_pow (by decide) _).trans (Nat.le_mul_of_pos_right _ hy)
  have h₂ := Nat.mul_le_mul_right Y (Nat.pow_le_pow_right
    (by omega : 0 < P) (by decide : 8 ≤ 9))
  have h₃ := Nat.mul_le_mul_right Y (Nat.pow_le_pow_right
    (by omega : 0 < P) (by decide : 10 ≤ 11))
  linarith only [h₁,h₂,h₃,Nat.mul_le_mul_right (P^9*Y) hp]

end

end CurveCover
end Bounty

/-!
# Reduction to ordinary quadratics

Choose a prime band with top near width^0.9. Outside the quadratic
graphs the integer point bound has room to spare. The remaining
hypothesis GraphBound concerns exact equality with a rational
polynomial of degree at most two on a single interval.
-/

namespace Bounty

open Finset Filter ConvexPrimes Scales Paths Collisions IntegralDet RankTest PlaneLists
  CurveCover Polys
namespace GraphReduction

noncomputable section
open Classical

variable {q : ℕ → ℕ} {a i K H m p : ℕ} {X : Finset ℕ}

def idx (a : ℕ) := 9*2^a/1000
def rad (a : ℕ) := 2^(2^a+2^a/64)
def env (a K : ℕ) := (K+2)*a
def amp (a : ℕ) := 2^(2^(a-a/32))

/-- A quadratic is allowed arbitrary rational coefficients. -/
def ThinGraphs (a H K : ℕ) :=
  ∀ (q : ℕ → ℕ) (i : ℕ) (X : Finset ℕ), Valid q → Piece q i a H K X →
    ∀ P : Polynomial ℚ, P.natDegree ≤ 2 →
    (∀ t ∈ X, graph P (fun t => (Height q i t:ℤ)) t) → amp a * #X ≤ width a

def GraphBound : Prop :=
  ∀ H K : ℕ, 0 < H → 0 < K → ∀ᶠ a : ℕ in atTop, ThinGraphs a H K

theorem envelope (ha : 1200 ≤ a) (hk : K ≤ a) :
    10000*env a K ≤ 2^(a-a/16) := by
  have hh := j_dom (by omega : 60 ≤ a/4)
  unfold env
  rw [← mul_assoc]
  refine le_trans (Nat.mul_le_mul (by omega : 10000*(K+2) ≤ 2^(a/4))
    (by omega : a ≤ 2^(a/4))) ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem env_le (ha : 1200 ≤ a) (hk : K ≤ a) :
    10000*env a K ≤ 2^a := (envelope ha hk).trans
  (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))

theorem env_ge (a K : ℕ) : K*a + 2*a = env a K := by unfold env;ring

theorem idx_bounds (ha : 1200 ≤ a) :
    0 < idx a ∧ 88*2^a ≤ 10000*idx a ∧ 10000*idx a ≤ 90*2^a := by
  have := j_dom (by omega : 60 ≤ a)
  unfold idx
  omega

theorem psize (ha : 1200 ≤ a) (hp : p ∈ S (idx a)) :
    120*(rad a)^8 < p^10 := by
  have h₁ := (idx_bounds ha).2.1
  have h₂ := j_dom (by omega : 60 ≤ a)
  have hl : 2^(100*idx a-6) ≤ p := by
    have hx : Y (idx a) = 64 * 2^(100*idx a-6) := by
      rw [show (64:ℕ) = 2^6 by norm_num,Y,← pow_add]
      congr 1
      omega
    have hh := ((S_iff _ _).mp hp).2.2
    omega
  refine lt_of_lt_of_le ?_ (Nat.pow_le_pow_left hl 10)
  refine lt_of_le_of_lt (Nat.mul_le_mul_right _ (show 120 ≤ 2^7 by norm_num)) ?_
  rw [rad,← pow_mul,← pow_add,← pow_mul]
  exact Nat.pow_lt_pow_right (by decide) (by omega)

theorem mass_enough (ha : 1200 ≤ a) (hk : K ≤ a) :
    (2^(env a K))^6 ≤ #(S (idx a)) := by
  obtain ⟨hi,hlo,hhi⟩ := idx_bounds ha
  have h₁ := env_le ha hk
  have h₂ := j_dom (by omega : 60 ≤ a)
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 400*idx a)
  refine le_trans ?_ (mass_card hi)
  refine (Nat.mul_le_mul_right _ (show 400*idx a ≤ 2^(a+10) by rw [pow_add];omega)).trans ?_
  rw [Y,← pow_mul,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cost_size (ha : 1200 ≤ a) (hk : K ≤ a) :
    2*lossFactor a*((2^(env a K))^11 * Y (idx a)) ≤ width a := by
  have hh := env_le ha hk
  have h₁ := (idx_bounds ha).2.2
  have h₂ := j_dom (by omega : 60 ≤ a)
  have h₃ : 128*2^(a-a/16) ≤ 2^a := by
    rw [show 128 = 2^7 by norm_num,← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [lossFactor,Y,width,← pow_succ',← pow_mul,← pow_add,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem graph_size (ha : 1200 ≤ a) (hk : K ≤ a) :
    2*lossFactor a*2^(env a K) ≤ amp a := by
  have hh := envelope ha hk
  have hm : 2 * 2^(a-a/16) ≤ 2^(a-a/32) := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hp : 0 < 2^(a-a/16) := by positivity
  rw [lossFactor,amp,← pow_succ',← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem costs (ha : 1200 ≤ a) (hk : K ≤ a) (hm : m ≤ 2^(K*a)) :
    Jets.jetBits m (heightBits a) < #(S (idx a)) ∧
    2*lossFactor a*residueCost m (heightBits a) (Y (idx a)) ≤ width a ∧
    2*lossFactor a*m ≤ amp a ∧ m ≤ 2^(heightBits a) := by
  have he := env_ge a K
  have h₁ : 16 ≤ 2^(env a K) := le_trans (by omega : 16 ≤ env a K) Nat.lt_two_pow_self.le
  have h₂ : m ≤ 2^(env a K) := hm.trans (Nat.pow_le_pow_right (by decide) (by omega))
  have h₃ : heightBits a ≤ 2^(env a K) := by
    refine (Nat.mul_le_mul_right _ (show 3 ≤ 2^2 by decide)).trans ?_
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  obtain ⟨hj,ht⟩ := cost_estimates h₁ h₂ h₃ (Y := Y (idx a)) (by unfold Y;positivity)
  have hl := env_le ha hk
  exact ⟨hj.trans (mass_enough ha hk),
    (Nat.mul_le_mul_left _ ht).trans (cost_size ha hk),
    (Nat.mul_le_mul_left _ h₂).trans (graph_size ha hk),
    hm.trans (Nat.pow_le_pow_right (by decide) (by unfold heightBits;omega))⟩

theorem box (h : Valid q) (hw : Piece q i a H K X) (ha : 1200 ≤ a) (hh : H ≤ a)
    {t : ℕ} (ht : t ∈ X) : t ≤ rad a ∧ Height q i t ≤ (rad a)^2 := by
  have h₀ := j_dom (by omega : 60 ≤ a)
  have h₁ : H ≤ 2^(2^a/64) := le_trans (by omega : H ≤ 2^a/64) Nat.lt_two_pow_self.le
  have ht' := hw.inside t ht
  have hs : Slope q i t ≤ H*width a :=
    (Nat.sub_le_sub_right (h.gap_mono (Nat.add_le_add_left ht'.le i)) _).trans hw.drift
  have hr : rad a = width a*2^(2^a/64) := pow_add _ _ _
  have hwr : width a ≤ rad a := by rw [hr];exact Nat.le_mul_of_pos_right _ (by positivity)
  refine ⟨ht'.le.trans hwr, (height_le h i t).trans ?_⟩
  rw [sq]
  refine Nat.mul_le_mul (ht'.le.trans hwr) (hs.trans ?_)
  rw [hr,mul_comm H]
  exact Nat.mul_le_mul_left _ h₁

theorem restrict (ha : 1200 ≤ a) (hk : K ≤ a) (hh : H ≤ a)
    (hg : ThinGraphs a H K) : Restriction a H K := by
  intro q i X h hw m hm c hc hs he
  let z := fun t => (Height q i t : ℤ)
  obtain ⟨hj,hcost,hg',hm'⟩ := costs ha hk hm
  have hz : 0 < amp a := by unfold amp;positivity
  have h₀ : H ≤ width a := hh.trans (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le)
  have hu : ∀ t ∈ X, t ≤ 2^(heightBits a) ∧ (z t).natAbs ≤ 2^(heightBits a) :=
    fun _ ht => bit_bounds h hw h₀ ht
  have hx : ∀ t ∈ X, t ≤ rad a := fun t ht => (box h hw ha hh ht).1
  have hy : ∀ t ∈ X, (z t).natAbs ≤ (rad a)^2 := fun t ht => (box h hw ha hh ht).2
  have hv : ∀ t ∈ X, vanishes c z t := fun t ht => he t ht
  have hcard := algebraic_cover (Y := Y (idx a)) (G := width a / amp a) hc
    (new_primes (idx a)) hj (by unfold rad;positivity : 0 < rad a) (fun _ hp => psize ha hp)
    (fun _ hp => ((S_iff _ _).mp hp).2.1) hx hy hu hm' hs hv (by
      intro P hp V hV he'
      rw [Nat.le_div_iff_mul_le hz,mul_comm]
      exact hg q i V h (hw.sub hV) P hp he')
  have hb := Nat.mul_le_mul_left (2*lossFactor a) hcard
  have hu' := (Nat.mul_le_mul_right (width a / amp a) hg').trans
    (Nat.mul_div_le (width a) (amp a))
  linarith only [hcost,hb,hu']

theorem curves_of_graphs (h : GraphBound) : CurveBound := by
  intro H K hh hk
  filter_upwards [h H K hh hk,eventually_ge_atTop (1200+H+K)] with a ha hle
  exact restrict (by omega) (by omega) (by omega) ha

theorem target_of_graphs (h : GraphBound) : Bounty.Statement :=
  target_of_curves (curves_of_graphs h)

end

end GraphReduction
end Bounty

/-!
# Counts in a full period and a truncated interval

Use the Chinese remainder theorem to identify one period with the
dependent product of the residue spaces. The possible remainder
has at most the length of the period.
-/

namespace Bounty

open Finset Bounty.Cycle
namespace SieveCRT

noncomputable section
open Classical

abbrev Lists := ∀ p : ℕ, Finset (ZMod p)

variable {p n m : ℕ} {F : Finset ℕ} {A : Lists}

def meets (A : Lists) (F : Finset ℕ) (t : ℕ) := ∀ p ∈ F, (t:ZMod p) ∈ A p

def count (A : Lists) (F : Finset ℕ) (n : ℕ) := #{t ∈ range n | meets A F t}

def rate (A : Lists) (p : ℕ) := (#(A p):ℝ) / (p:ℝ)

theorem complete (A : Lists) (hf : primes F) : count A F (modulus F) = ∏ p ∈ F, #(A p) := by
  let _ : ∀ p : F, NeZero p.val := fun p => ⟨(hf p.val p.property).ne_zero⟩
  let g := fun t : ℕ => fun p : F => (t : ZMod p.val)
  have hi {x y : ℕ} (hx : x < modulus F) (hy : y < modulus F) (he : g x = g y) : x = y := by
    have hm : x ≡ y [MOD modulus F] := by
      rw [crt _ hf]
      exact fun p hp => (ZMod.natCast_eq_natCast_iff _ _ _).mp (congrFun he ⟨p,hp⟩)
    exact hm.eq_of_lt_of_lt hx hy
  let f := fun t : Fin (modulus F) => g t.val
  have hbij : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨fun u v he => Fin.ext (hi u.isLt v.isLt he),?_⟩
    rw [Fintype.card_fin,Fintype.card_pi]
    simp only [ZMod.card]
    exact (prod_coe_sort F id).symm
  let T := Fintype.piFinset (fun p : F => A p.val)
  have ht : #T = ∏ p ∈ F, #(A p) := by
    rw [Fintype.card_piFinset]
    exact prod_coe_sort F fun p => #(A p)
  rw [← ht]
  apply card_bij (fun t _ => g t)
  · intro t h
    exact Fintype.mem_piFinset.mpr (fun p => (mem_filter.mp h).2 p.val p.property)
  · intro a ha b hb
    exact hi (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1)
  · intro s hs
    obtain ⟨u,hu⟩ := hbij.2 s
    subst s
    exact ⟨u.val,mem_filter.mpr ⟨mem_range.mpr u.isLt,
      fun p hp => Fintype.mem_piFinset.mp hs ⟨p,hp⟩⟩,rfl⟩

theorem plus_period (A : Lists) (hf : primes F) (n : ℕ) :
    count A F (modulus F+n) = count A F (modulus F) + count A F n := by
  unfold count
  simp only [card_filter,sum_range_add]
  congr 1
  apply sum_congr rfl
  intro t _
  have ht : modulus F + t ≡ t [MOD modulus F] := by
    simpa only [zero_add] using (Nat.modEq_zero_iff_dvd.mpr (dvd_refl (modulus F))).add_right t
  have he : meets A F (modulus F+t) ↔ meets A F t := by
    unfold meets
    refine forall_congr' fun p => forall_congr' fun hp => ?_
    rw [(ZMod.natCast_eq_natCast_iff _ _ _).mpr ((crt F hf).mp ht p hp)]
  simp only [he]

theorem rate_nonneg (A : Lists) (p : ℕ) : 0 ≤ rate A p := by unfold rate;positivity

theorem rate_le (A : Lists) (hp : p.Prime) : rate A p ≤ 1 := by
  let _ : NeZero p := ⟨hp.ne_zero⟩
  rw [rate,div_le_iff₀ (by exact_mod_cast hp.pos),one_mul]
  exact Nat.cast_le.mpr ((A p).card_le_univ.trans_eq (ZMod.card p))

theorem prod_rate_le (A : Lists) (hf : primes F) : ∏ p ∈ F, rate A p ≤ 1 :=
  prod_le_one₀ (fun p _ => rate_nonneg A p) (fun p hp => rate_le A (hf p hp))

theorem complete_real (A : Lists) (hf : primes F) :
    (count A F (modulus F) : ℝ) = (modulus F:ℝ) * ∏ p ∈ F, rate A p := by
  rw [complete A hf,modulus,Nat.cast_prod,Nat.cast_prod,← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [rate,mul_div_cancel₀ _ (by exact_mod_cast (hf p hp).ne_zero)]

theorem error (A : Lists) (hf : primes F) (n : ℕ) :
    |(count A F n : ℝ) - n * ∏ p ∈ F, rate A p| ≤ modulus F := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hh : n < modulus F
    · have hx : (count A F n:ℝ) ≤ n := Nat.cast_le.mpr
        ((card_filter_le _ _).trans_eq (card_range _))
      have hn : (n:ℝ) ≤ modulus F := Nat.cast_le.mpr hh.le
      have hp : 0 ≤ ∏ p ∈ F, rate A p := prod_nonneg fun _ _ => rate_nonneg _ _
      rw [abs_le]
      constructor
      · linarith [mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) (prod_rate_le A hf),
          Nat.cast_nonneg (α := ℝ) (count A F n)]
      · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hp]
    · let t := n-modulus F
      have ht : t < n := by have := mod_pos hf;unfold t;omega
      have he : n = modulus F+t := (Nat.add_sub_of_le (le_of_not_gt hh)).symm
      rw [he,plus_period A hf,Nat.cast_add,Nat.cast_add,complete_real A hf,add_mul, add_sub_add_left_eq_sub
        ]
      exact ih t ht

end

end SieveCRT
end Bounty

/-!
# A finite sieve with explicit remainder

Induct on the unused primes. At each level the error splits into
an untested term and one extra required congruence. The resulting
factorial tail gives an exponential saving in the sum of local rates.
-/

namespace Bounty

open Finset Bounty.Cycle SieveCRT
namespace Brun

noncomputable section
open Classical

variable {A : Lists} {F J : Finset ℕ} {p n Z h : ℕ}

def avoid (A : Lists) (F : Finset ℕ) (t : ℕ) := ∀ p ∈ F, (t:ZMod p) ∉ A p

def sift (A : Lists) (n : ℕ) (J F : Finset ℕ) :=
  #{t ∈ range n | meets A J t ∧ avoid A F t}

def mass (A : Lists) (F : Finset ℕ) := ∑ p ∈ F, rate A p

def main (A : Lists) (n : ℕ) (J : Finset ℕ) := (n:ℝ)*(∏ p ∈ J, rate A p)
def predicted (A : Lists) (n : ℕ) (J F : Finset ℕ) :=
  main A n J * ∏ p ∈ F, (1-rate A p)

def rem (Z h : ℕ) (J F : Finset ℕ) := (modulus J:ℝ)*(1+(Z:ℝ)*#F)^h

def tail (x : ℝ) (h : ℕ) := x^h / (h.factorial:ℝ)

theorem increment {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ℕ) :
    x^(h+1) + (h+1:ℝ)*y*x^h ≤ (x+y)^(h+1) := by
  induction h with
  | zero => simp
  | succ h ih =>
    push_cast
    have h₁ := mul_le_mul_of_nonneg_left ih hx
    have h₂ := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hx (le_add_of_nonneg_right hy) (h+1)) hy
    rw [pow_succ (x+y) (h+1),pow_succ x (h+1)]
    rw [pow_succ x h] at h₁ h₂ ⊢
    linarith

theorem tail_step {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (h : ℕ) :
    tail x (h+1)+y*tail x h ≤ tail (y+x) (h+1) := by
  unfold tail
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,Nat.cast_one]
  have hf : (0:ℝ) < h.factorial := by exact_mod_cast Nat.factorial_pos _
  rw [add_comm y x]
  field_simp
  linarith only [increment hx hy h]

theorem sift_step (A : Lists) (n : ℕ) (J F : Finset ℕ) (p : ℕ) :
    sift A n J (insert p F) + sift A n (insert p J) F = sift A n J F := by
  let Q := fun t : ℕ => (t:ZMod p) ∈ A p
  let X := {t ∈ range n | meets A J t ∧ avoid A F t}
  have h₁ : sift A n J (insert p F) = #(X.filter (fun t => ¬Q t)) := by
    unfold sift X
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro t _
    simp only [meets,avoid,Q,forall_mem_insert]
    tauto
  have h₂ : sift A n (insert p J) F = #(X.filter Q) := by
    unfold sift X
    rw [filter_filter]
    congr 1
    apply filter_congr
    intro t _
    simp only [meets,avoid,Q,forall_mem_insert]
    tauto
  rw [h₁,h₂,add_comm]
  exact card_filter_add_card_filter_not Q

theorem main_pos (A : Lists) (n : ℕ) (J : Finset ℕ) :
    0 ≤ main A n J := mul_nonneg (by positivity) (prod_nonneg fun _ _ => rate_nonneg _ _)

theorem mass_pos (A : Lists) (F : Finset ℕ) : 0 ≤ mass A F :=
  sum_nonneg fun _ _ => rate_nonneg _ _

theorem main_insert (A : Lists) (n : ℕ) (hp : p ∉ J) :
    main A n (insert p J) = main A n J * rate A p := by
  rw [main,prod_insert hp,main]
  ring

theorem predicted_step (A : Lists) (n : ℕ) (hp : p ∉ J) (hf : p ∉ F) :
    predicted A n J (insert p F) + predicted A n (insert p J) F = predicted A n J F := by
  unfold predicted
  rw [prod_insert hf,main_insert A n hp]
  ring

theorem rem_step (hp : p ∉ J) (hf : p ∉ F) (hZ : p ≤ Z) (h : ℕ) :
    rem Z (h+1) J F + rem Z h (insert p J) F ≤ rem Z (h+1) J (insert p F) := by
  let x := 1+(Z:ℝ)*#F
  have hx : 0 ≤ x := by unfold x;positivity
  have hh : x^(h+1)+(p:ℝ)*x^h ≤ (x+Z)^(h+1) := by
    refine le_trans ?_ (increment hx (Nat.cast_nonneg Z) h)
    have hp' : (p:ℝ) ≤ Z := Nat.cast_le.mpr hZ
    gcongr
    exact hp'.trans (le_mul_of_one_le_left (by positivity) (by simp))
  unfold rem
  rw [card_insert_of_notMem hf,Nat.cast_add,Nat.cast_one,
    show modulus (insert p J) = p*modulus J from prod_insert hp,Nat.cast_mul]
  rw [mul_add (Z:ℝ),mul_one,← add_assoc]
  unfold x at hh
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) (modulus J))]

theorem predicted_bds (A : Lists) (n : ℕ) (J : Finset ℕ) (hf : primes F) :
    0 ≤ predicted A n J F ∧ predicted A n J F ≤ main A n J := by
  have hn : ∀ p ∈ F, 0 ≤ 1-rate A p := fun p hp => sub_nonneg.mpr (rate_le _ (hf p hp))
  exact ⟨mul_nonneg (main_pos _ _ _) (prod_nonneg hn),
    mul_le_of_le_one_right (main_pos _ _ _)
      (prod_le_one₀ hn (fun _ _ => sub_le_self _ (rate_nonneg _ _)))⟩

theorem crude (A : Lists) (n Z : ℕ) (hj : primes J) (hf : primes F) :
    |(sift A n J F:ℝ)-predicted A n J F| ≤ rem Z 0 J F + main A n J * tail (mass A F) 0 := by
  have hs : sift A n J F ≤ count A J n := card_le_card
    (fun _ ht => mem_filter.mpr ⟨(mem_filter.mp ht).1,(mem_filter.mp ht).2.1⟩)
  have he : (count A J n : ℝ)-main A n J ≤ modulus J := (abs_le.mp (error A hj n)).2
  have ht := Nat.cast_le (α := ℝ) |>.mpr hs
  obtain ⟨hp,hl⟩ := predicted_bds A n J hf
  simp only [rem,tail,pow_zero,mul_one,Nat.factorial_zero,Nat.cast_one,div_one]
  rw [abs_le]
  constructor
  · linarith [Nat.cast_nonneg (α := ℝ) (sift A n J F),Nat.cast_nonneg (α := ℝ) (modulus J)]
  · linarith

theorem truncated (A : Lists) (n : ℕ) (hj : primes J) (hf : primes F)
    (hd : Disjoint J F) (hz : ∀ p ∈ F, p ≤ Z) (h : ℕ) :
    |(sift A n J F:ℝ)-predicted A n J F| ≤ rem Z h J F + main A n J * tail (mass A F) h := by
  induction F using Finset.induction_on generalizing J h with
  | empty =>
    have he : sift A n J ∅ = count A J n := by simp [sift,count,avoid]
    rw [he]
    simp only [predicted,prod_empty,mul_one,rem,card_empty,Nat.cast_zero,mul_zero,add_zero,
      one_pow,main]
    refine le_add_of_le_of_nonneg (error A hj n) ?_
    have hn := main_pos A n J
    have hp := mass_pos A ∅
    exact mul_nonneg hn (div_nonneg (pow_nonneg hp _) (by positivity))
  | @insert p F hp ih =>
    have hf' : primes F := fun r hr => hf r (mem_insert_of_mem hr)
    have h₁ := hf p (mem_insert_self _ _)
    have hz' := fun r (hr : r ∈ F) => hz r (mem_insert_of_mem hr)
    have ⟨h₂,h₃⟩ := disjoint_insert_right.mp hd
    have hj' : primes (insert p J) := by
      intro r hr
      rcases mem_insert.mp hr with rfl | hr
      · exact h₁
      · exact hj r hr
    cases h with
    | zero => exact crude A n Z hj hf
    | succ h =>
      have ha := ih hj hf' h₃ hz' (h+1)
      have hb := ih hj' hf' (disjoint_insert_left.mpr ⟨hp,h₃⟩) hz' h
      have hc := rem_step h₂ hp (hz p (mem_insert_self _ _)) h
      have ht := tail_step (mass_pos A F) (rate_nonneg A p) h
      have ht' := mul_le_mul_of_nonneg_left ht (main_pos A n J)
      rw [main_insert A n h₂] at hb
      rw [show mass A (insert p F) = rate A p + mass A F from sum_insert hp]
      have he := Nat.cast_add (R := ℝ) (sift A n J (insert p F)) (sift A n (insert p J) F)
      rw [sift_step] at he
      have he' := predicted_step A n h₂ hp
      rw [abs_le] at ha hb ⊢
      constructor <;> linarith only [ha.1,ha.2,hb.1,hb.2,hc,ht',he,he']

theorem excess {x : ℝ} {R : ℕ} (hx : 0 ≤ x)
    (hl : (R:ℝ) ≤ x) (hu : 8*x ≤ h) :
    (2:ℝ)^R * (Real.exp (-x) + tail x h) ≤ 2 := by
  have hr : R ≤ h := by exact_mod_cast (show (R:ℝ) ≤ h by linarith)
  have he : (2:ℝ)^R ≤ Real.exp x := by
    rw [← Real.log_le_iff_le_exp (by positivity),Real.log_pow]
    exact (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9])).trans hl
  have he' : Real.exp (2*x) ≤ (2:ℝ)^(h-R) := by
    rw [← Real.le_log_iff_exp_le (by positivity),Real.log_pow,Nat.cast_sub hr]
    have hr' : (R:ℝ) ≤ h := by exact_mod_cast hr
    linarith [mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (sub_nonneg.mpr hr')]
  have h₁ : (2:ℝ)^R * Real.exp (-x) ≤ 1 := by
    rw [Real.exp_neg,← div_eq_mul_inv,div_le_one (Real.exp_pos _)]
    exact he
  have h₂ : (2:ℝ)^R * tail x h ≤ 1 := by
    have ht := (Real.pow_div_factorial_le_exp (2*x) (by positivity) h).trans he'
    rw [mul_pow,mul_div_assoc,← tail] at ht
    apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < 2^(h-R))
    rw [mul_one,← mul_assoc,← pow_add,Nat.sub_add_cancel hr]
    exact ht
  rw [mul_add]
  linarith

theorem no_hits (A : Lists) (n : ℕ) (hf : primes F) (hz : ∀ p ∈ F, p ≤ Z)
    {R : ℕ} (hl : (R:ℝ) ≤ mass A F) (hu : 8*mass A F ≤ h)
    {X : Finset ℕ} (hx : ∀ t ∈ X, t < n) (ha : ∀ t ∈ X, avoid A F t) :
    2^R*#X ≤ 2*n + 2^R*(1+Z*#F)^h := by
  have hcard : #X ≤ sift A n ∅ F := by
    apply card_le_card
    intro t ht
    exact mem_filter.mpr ⟨mem_range.mpr (hx t ht),by simp [meets],ha t ht⟩
  have hu₀ : ∏ p ∈ F, (1-rate A p) ≤ Real.exp (-mass A F) := by
    rw [mass,← sum_neg_distrib,Real.exp_sum]
    exact prod_le_prod₀ (fun p hp => sub_nonneg.mpr (rate_le A (hf p hp)))
      (fun p _ => by linarith [Real.add_one_le_exp (-rate A p)])
  have hb := (abs_le.mp (truncated A n (J := ∅) (by simp [primes]) hf
    (by simp) hz h)).2
  simp only [predicted,main,prod_empty,mul_one,rem,modulus,Nat.cast_one,one_mul] at hb
  have hh : (#X:ℝ) ≤ n*(Real.exp (-mass A F)+tail (mass A F) h) +
      (1+(Z:ℝ)*#F)^h := by
    linarith only [Nat.cast_le (α := ℝ) |>.mpr hcard,hb,
      mul_le_mul_of_nonneg_left hu₀ (Nat.cast_nonneg (α := ℝ) n)]
  have he := excess (mass_pos A F) hl hu
  have hs : (2:ℝ)^R*#X ≤ 2*n + (2:ℝ)^R*(1+(Z:ℝ)*#F)^h := by
    linarith only [mul_le_mul_of_nonneg_left hh (by positivity : (0:ℝ) ≤ 2^R),
      mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) n)]
  exact_mod_cast hs

end

end Brun
end Bounty
