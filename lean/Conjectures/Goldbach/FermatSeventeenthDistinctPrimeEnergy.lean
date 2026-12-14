import Mathlib.Order.Filter.FilterProduct
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Algebraic.Defs
import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Differential
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Counting
import Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy.Normal

-- GermRat
section
namespace Pow841

open Filter Polynomial

theorem germConst {ι : Type} (l : Ultrafilter ι) (q : ℚ) :
    algebraMap ℚ (Germ (l : Filter ι) ℚ) q =
      Germ.ofFun (fun _ : ι => q) := by
  let e : ℚ →+* Germ (l : Filter ι) ℚ :=
    (Germ.coeRingHom (l : Filter ι)).comp (Pi.constRingHom ι ℚ)
  rw [RingHom.ext_rat (algebraMap ℚ (Germ (l : Filter ι) ℚ)) e]
  rfl

theorem germEval {ι : Type} (l : Ultrafilter ι) (f : ι → ℚ) (P : Polynomial ℚ) :
    aeval (f : Germ (l : Filter ι) ℚ) P = Germ.ofFun (fun i => P.eval (f i)) := by
  induction P using Polynomial.induction_on with
  | C a => simpa only [aeval_C, eval_C] using germConst l a
  | add P Q hP hQ =>
    simp only [map_add, eval_add, hP, hQ]
    rfl
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, h, aeval_X]
    simp only [eval_mul, eval_X]
    rfl

theorem germRat {ι : Type} (l : Ultrafilter ι) (x : Germ (l : Filter ι) ℚ)
    (h : IsAlgebraic ℚ x) : ∃ q : ℚ, x = q := by
  classical
  induction x using Germ.inductionOn with
  | _ f =>
    obtain ⟨P, hP, hp⟩ := h
    rw [germEval] at hp
    have he : ∀ᶠ i in l, P.eval (f i) = 0 :=
      (Germ.coe_eq (f := fun i => P.eval (f i)) (g := fun _ => 0)).mp hp
    have hm : ∀ᶠ i in l, ∃ q ∈ P.roots.toFinset, f i = q := he.mono fun i hi =>
      ⟨f i, Multiset.mem_toFinset.mpr ((mem_roots hP).mpr hi), rfl⟩
    obtain ⟨q, _, hq⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := l) (P := fun (q : ℚ) i => f i = q) P.roots.toFinset.finite_toSet).mp hm
    refine ⟨q, ?_⟩
    change _ = algebraMap ℚ (Germ (l : Filter ι) ℚ) q
    rw [germConst]
    exact (Germ.coe_eq (f := f) (g := fun _ => q)).mpr hq

end Pow841
end

-- EVal
section
noncomputable section
namespace Energy44

open Filter Finset

variable {I : Type}

lemma val_large_rat (q : ℚ) {p : ℕ} (hp : q.num.natAbs + q.den < p) :
    padicValRat p q = 0 := by
  by_cases h0 : q = 0
  · rw [h0,padicValRat.zero]
  have hn : 0 < q.num.natAbs := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr h0)
  have ht := Nat.not_dvd_of_pos_of_lt hn (show q.num.natAbs < p by omega)
  have hd := Nat.not_dvd_of_pos_of_lt q.den_pos (show q.den < p by omega)
  rw [padicValRat_def,padicValInt,multiplicity_eq_zero_of_not_dvd ht,
      multiplicity_eq_zero_of_not_dvd hd]
  norm_num

lemma val_primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) :
    padicValRat p q = 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact q.Prime := ⟨hq⟩
  rw [padicValRat.of_nat,multiplicity_primes hne,Nat.cast_zero]

lemma val_prod {p : ℕ} (hp : p.Prime) (s : Finset (Fin 6)) (f : Fin 6 → ℚ) (hf : ∀ j, f j ≠ 0) :
    padicValRat p (∏ i ∈ s, f i) = ∑ i ∈ s, padicValRat p (f i) := by
  let : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha,
      padicValRat.mul (hf a) (prod_ne_zero_iff.mpr (fun i _ => hf i)), ih]

lemma val_sum_nonneg {p : ℕ} (hp : p.Prime) (s : Finset (Fin 6))
    (f : Fin 6 → ℚ) (hf : ∀ i ∈ s, 0 ≤ padicValRat p (f i)) :
    0 ≤ padicValRat p (∑ i ∈ s, f i) := by
  let : Fact p.Prime := ⟨hp⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_insert ha]
    by_cases he : f a + ∑ i ∈ s, f i = 0
    · simp [he]
    exact (le_min (hf a (mem_insert_self _ _))
      (ih (fun i hi => hf i (mem_insert_of_mem hi)))).trans
        (padicValRat.min_le_padicValRat_add he)

lemma val_exponent (v : Fin 6 → ℕ) (hp : ∀ j, (v j).Prime) (hi : Function.Injective v)
    (n : Fin 6 → ℤ) (a : Fin 6) :
    padicValRat (v a) (∏ j, (v j:ℚ) ^ n j) = n a := by
  let : Fact (v a).Prime := ⟨hp a⟩
  have hn : ∀ j, (v j:ℚ) ^ n j ≠ 0 :=
    fun j => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hp j).ne_zero)
  rw [val_prod (hp a) _ _ hn,sum_eq_single a]
  · rw [padicValRat.zpow,padicValRat.self (hp a).one_lt,mul_one]
  · intro j _ hj
    rw [padicValRat.zpow,val_primes (hp a) (hp j) (hi.ne hj.symm),mul_zero]
  · simp

lemma val_root {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hi : p ≠ q)
    (u : ℚ) (m : ℕ) (n : ℤ) (c : ℚ) (hc : c ≠ 0)
    (hv : padicValRat p c = 0) (he : u ^ m = c * ((p:ℚ) / (q:ℚ)) ^ n) : (m:ℤ) ∣ n := by
  let : Fact p.Prime := ⟨hp⟩
  have h1 : (p:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2 : (q:ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hd := congrArg (padicValRat p) he
  rw [padicValRat.pow,padicValRat.mul hc (zpow_ne_zero _ (div_ne_zero h1 h2)),
    padicValRat.zpow,padicValRat.div h1 h2,hv,padicValRat.self hp.one_lt,
    val_primes hp hq hi,zero_add,sub_zero,mul_one] at hd
  exact ⟨_,hd.symm⟩


lemma val_negative (v : Fin 6 → ℕ) (hp : ∀ j, (v j).Prime) (hi : Function.Injective v)
    (c : Fin 6 → ℚ) (a : Fin 6) (ha : c a ≠ 0)
    (hv : ∀ j, padicValRat (v a) (c j) = 0) (r : ℤ) (hr : r < 0) :
    ∑ j, c j * (v j:ℚ)^r ≠ 0 := by
  let : Fact (v a).Prime := ⟨hp a⟩
  let f := fun j => c j * (v j:ℚ)^r
  have hn : ∀ j, (v j:ℚ)^r ≠ 0 :=
    fun j => zpow_ne_zero _ (Nat.cast_ne_zero.mpr (hp j).ne_zero)
  have he : padicValRat (v a) (f a) = r := by
    dsimp [f]
    rw [padicValRat.mul ha (hn a),hv,padicValRat.zpow,
        padicValRat.self (hp a).one_lt,zero_add,mul_one]
  have hg : ∀ j ∈ univ.erase a, 0 ≤ padicValRat (v a) (f j) := by
    intro j hj
    by_cases hc : c j = 0
    · simp [f,hc]
    have hj' := (mem_erase.mp hj).1
    dsimp [f]
    rw [padicValRat.mul hc (hn j),hv,padicValRat.zpow,val_primes (hp a) (hp j)
      (hi.ne hj'.symm),mul_zero,zero_add]
  intro h
  have eq : ∑ j ∈ univ.erase a, f j = -f a :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add _ f (mem_univ a)).trans h)
  have hs := val_sum_nonneg (hp a) _ f hg
  rw [eq,padicValRat.neg,he] at hs
  exact hr.not_ge hs

lemma val_eventual (l : Ultrafilter I) (v : I → Fin 6 → ℕ)
    (hlim : ∀ n : ℕ, ∀ᶠ i in (l : Filter I), ∀ j, n ≤ v i j) (q : ℚ) (a : Fin 6) :
    ∀ᶠ i in (l:Filter I), padicValRat (v i a) q = 0 :=
  (hlim (q.num.natAbs + q.den + 1)).mono fun _ hi => val_large_rat q (hi a)

end Energy44

end
end

-- EDataCore
section
noncomputable section
namespace Energy44

open Filter Finset
variable {I : Type}

lemma germ_cast (l : Ultrafilter I) (q : ℚ) :
    (q : Germ (l:Filter I) ℚ) = Germ.ofFun (fun _ : I => q) :=
  Pow841.germConst l q

lemma germ_product (l : Ultrafilter I) (f : Fin 6 → I → ℚ) :
    (∏ j, (f j : Germ (l:Filter I) ℚ)) =
      Germ.ofFun (fun i => ∏ j, f j i) := by
  have hd : (fun i => ∏ j, f j i) = ∏ j, f j := by funext i; exact (Finset.prod_apply i univ f).symm
  rw [hd]
  exact (map_prod (Germ.coeRingHom (l:Filter I)) f univ).symm

lemma germ_sum (l : Ultrafilter I) (f : Fin 6 → I → ℚ) :
    (∑ j, (f j : Germ (l:Filter I) ℚ)) =
      Germ.ofFun (fun i => ∑ j, f j i) := by
  have hd : (fun i => ∑ j, f j i) = ∑ j, f j := by funext i; exact (Finset.sum_apply i univ f).symm
  rw [hd]
  exact (map_sum (Germ.coeRingHom (l:Filter I)) f univ).symm

lemma data_core (l : Ultrafilter I) (v : I → Fin 6 → ℕ)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hlim : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j)
    (σ : Fin 6 → ℚ) (hs : ∀ j, σ j ≠ 0) :
    Data (fun j => (↑(fun i => (v i j:ℚ)) : Germ (l:Filter I) ℚ))
      (fun j => (↑(fun i => σ j * (v i j:ℚ)^17) : Germ (l:Filter I) ℚ)) σ := by
  refine ⟨?_,hs,?_,Pow841.germRat l,?_,?_⟩
  · intro j e
    have he : ∀ᶠ i in (l:Filter I), (v i j:ℚ) = 0 :=
      (Germ.coe_eq (f := fun i => (v i j:ℚ)) (g := fun _ => 0)).mp e
    obtain ⟨i,hi'⟩ := he.exists
    exact (Nat.cast_ne_zero.mpr (hp i j).ne_zero) hi'
  · intro j
    rw [germ_cast,← Germ.coe_pow,← Germ.coe_mul]
    rfl
  · intro n q eq a
    simp only [← Germ.coe_pow,germ_product,germ_cast] at eq
    have he : ∀ᶠ i in (l:Filter I), (∏ j, (v i j:ℚ)^n j) = q :=
      (Germ.coe_eq (f := fun i => ∏ j, (v i j:ℚ)^n j) (g := fun _ => q)).mp eq
    obtain ⟨i,hi',hv⟩ := (he.and (val_eventual l v hlim q a)).exists
    rw [← val_exponent (v i) (hp i) (hi i) n a,hi',hv]
  · intro a b hab u m n q _ hq eq
    induction u using Germ.inductionOn with
    | _ f =>
      have he : ∀ᶠ i in (l:Filter I), (f i)^m = q * ((v i a:ℚ) / (v i b:ℚ))^n := by
        apply (Germ.coe_eq (f := fun i => (f i)^m)
          (g := fun i => q * ((v i a:ℚ) / (v i b:ℚ))^n)).mp
        rw [germ_cast,← Germ.coe_pow,← Germ.coe_div,← Germ.coe_pow,← Germ.coe_mul] at eq
        exact eq
      obtain ⟨i,hi',hv⟩ := (he.and (val_eventual l v hlim q a)).exists
      exact val_root (hp i a) (hp i b) ((hi i).ne hab) (f i) m n q hq hv hi'

lemma negative_core (l : Ultrafilter I) (v : I → Fin 6 → ℕ)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hlim : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j)
    (c : Fin 6 → ℚ) (hc : ∀ i j, i ≠ j → c i ≠ 0 ∨ c j ≠ 0) (r : ℤ) (hr : r < 0) :
    ∑ j, (c j:Germ (l:Filter I) ℚ) * (↑(fun i => (v i j:ℚ)) : Germ (l:Filter I) ℚ)^r ≠ 0 := by
  have hx : ∃ j, c j ≠ 0 := (hc 0 1 (by decide)).elim (fun h => ⟨0,h⟩) fun h => ⟨1,h⟩
  obtain ⟨a,ha⟩ := hx
  intro eq
  simp only [germ_cast,← Germ.coe_pow,← Germ.coe_mul,germ_sum] at eq
  have he : ∀ᶠ i in (l:Filter I), (∑ j, c j * (v i j:ℚ)^r) = 0 :=
    (Germ.coe_eq (f := fun i => ∑ j, c j * (v i j:ℚ)^r) (g := fun _ => 0)).mp eq
  have hv : ∀ᶠ i in (l:Filter I), ∀ j, padicValRat (v i a) (c j) = 0 :=
    eventually_all.mpr fun j => val_eventual l v hlim (c j) a
  obtain ⟨i,hi',hv'⟩ := (he.and hv).exists
  exact val_negative (v i) (hp i) (hi i) c a ha hv' r hr hi'

end Energy44

end
end

-- EData
section
noncomputable section
namespace Energy44

open Filter Finset
variable {I : Type}

theorem dataGerm (l : Ultrafilter I) (v : I → Row)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hlim : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j) :
    Data (fun j => (↑(fun i => (v i j:ℚ)) : Germ (l:Filter I) ℚ))
      (fun j => (↑(fun i => term (v i) j) : Germ (l:Filter I) ℚ)) sign :=
  data_core l v hp hi hlim sign sign_ne

theorem notNegative (l : Ultrafilter I) (v : I → Row)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hlim : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j)
    (c : Slot → ℚ) (hc : ∀ i j, i ≠ j → c i ≠ 0 ∨ c j ≠ 0) (r : ℤ) (hr : r < 0) :
    ∑ j, (c j:Germ (l:Filter I) ℚ) * (↑(fun i => (v i j:ℚ)) : Germ (l:Filter I) ℚ)^r ≠ 0 :=
  negative_core l v hp hi hlim c hc r hr

end Energy44

end
end

-- EPositive
section
noncomputable section
namespace Energy44

open Filter Finset
variable {I : Type}

theorem positive (l : Ultrafilter I) (v : I → Row)
    (hp : ∀ i j, (v i j).Prime) (hi : ∀ i, Function.Injective (v i))
    (hbig : ∀ n : ℕ, ∀ᶠ i in (l:Filter I), ∀ j, n ≤ v i j)
    (hg : ∃ g, Normal (XT l v) g) :
    ∃ (r : ℕ) (c : Slot → ℚ), 0 < r ∧
      (∀ i j, i ≠ j → c i ≠ 0 ∨ c j ≠ 0) ∧
      (r = 17 → ∀ i j, i ≠ j → c i * sign j ≠ c j * sign i) ∧
      ∀ᶠ i in (l:Filter I), ∑ j, c j * (v i j:ℚ)^r = 0 := by
  obtain ⟨g,hn⟩ := hg
  obtain ⟨r,c,hr,hc,hd,he⟩ := weighted (dataGerm l v hp hi hbig) hn
  have hr' : 0 ≤ r := le_of_not_gt (fun h => notNegative l v hp hi hbig c hc r h he)
  lift r to ℕ using hr'
  refine ⟨r,c,by omega,hc,fun e => hd (by omega),?_⟩
  simp only [zpow_natCast,germ_cast,← Germ.coe_pow,← Germ.coe_mul,germ_sum] at he
  exact (Germ.coe_eq (f := fun i => ∑ j, c j * (v i j:ℚ)^r) (g := fun _ => 0)).mp he

end Energy44

end
end

-- Final44
section
/- If the target estimate fails, select a generic row simultaneously
   avoiding each finite list of sparse exceptions. In the resulting
   field of germs the normal relation forces an additional power sum,
   whereas each individual relation of that type defines a sparse set. -/
namespace Energy44
open Filter

theorem whole : Sparse (fun _ => True) := by
  classical
  by_contra h
  choose v hv he using selectRows h
  let l : Ultrafilter Stage := Ultrafilter.of atTop
  have hl : (l : Filter Stage) ≤ atTop := Ultrafilter.of_le _
  have hn := selectedNormal hl hv he
  obtain ⟨r,c,hr,hc,hd,hw⟩ := positive l v (fun t => (hv t).prime)
    (fun t => (hv t).inj) (selectedBig hl hv) hn
  have ha := selectedAvoid hl hv _ (sparseWeighted r hr c hc hd)
  obtain ⟨t,ht,ht'⟩ := (hw.and ha).exists
  exact ht' ht

end Energy44

theorem Conjectures.Goldbach.FermatSeventeenthDistinctPrimeEnergy : (by
  classical
  exact
    ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
      ∀ (K : ℕ) (P : Finset ℕ), 2 ≤ K →
        (∀ p ∈ P, p.Prime ∧ K < p ∧ p ≤ 2*K) →
        let T := (Finset.univ : Finset (Fin 3 → ↥P))
        (((T.product T).filter (fun uv =>
          Function.Injective (Sum.elim uv.1 uv.2) ∧
            (∑ i : Fin 3, (uv.1 i : ℕ)^17) = ∑ i : Fin 3, (uv.2 i : ℕ)^17)).card : ℝ)
             ≤ C*(K:ℝ)^ε*(P.card:ℝ)^3) := by
  exact Energy44.reduce Energy44.whole
end
