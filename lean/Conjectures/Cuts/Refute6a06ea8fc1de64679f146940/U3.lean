import Conjectures.Cuts.Refute6a06ea8fc1de64679f146940.Base
namespace GU
open Finset
noncomputable def del {G : Type} [Add G] (f : G → ℂ) (h : Fin 3 → G) (x : G) :=
  (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) f x

theorem delProd {p n : ℕ} (f : ZMod p → ℂ) (h : Fin 3 → Fin n → ZMod p) (x : Fin n → ZMod p) :
    del (fun z => ∏ i, f (z i)) h x = ∏ i, del f (fun j => h j i) (x i) := by
  simp only [del,List.ofFn_succ,List.ofFn_zero,List.foldr_cons,List.foldr_nil,Pi.add_apply,
    star_prod,← Finset.prod_mul_distrib]

theorem tensor {p n : ℕ} [Fact p.Prime] (f : ZMod p → ℂ) :
    (((p:ℂ)^n)^4)⁻¹ * ∑ x : Fin n → ZMod p, ∑ h : Fin 3 → Fin n → ZMod p,
      del (fun z => ∏ i, f (z i)) h x =
    (((p:ℂ)^4)⁻¹ * ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, del f h x)^n := by
  let e : (Fin 3 → Fin n → ZMod p) ≃ (Fin n → Fin 3 → ZMod p) :=
    ⟨fun h i j => h j i,fun h j i => h i j,fun _ => rfl,fun _ => rfl⟩
  rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, Nat.mul_comm 4 n,
    Fintype.sum_pow (fun x => ∑ h : Fin 3 → ZMod p, del f h x)]
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Fintype.prod_sum (fun i h => del f h (x i))]
  exact Fintype.sum_equiv e _ _ (fun h => delProd f h x)

private lemma expDiff (a b : ℝ) : e a * star (e b) = e (a-b) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,Complex.ofReal_sub]
  ring

private lemma rect {p : ℕ} [Fact p.Prime] (x a b : ZMod p)
    (hx : x.val < p/4) (ha : (x+a).val < p/4)
    (hb : (x+b).val < p/4) (hab : (x+a+b).val < p/4) :
    (x+a+b).val + x.val = (x+a).val + (x+b).val := by
  rw [← ZMod.val_add_of_lt (a:=x+a+b) (b:=x) (by omega),
      ← ZMod.val_add_of_lt (a:=x+a) (b:=x+b) (by omega)]
  congr 1
  abel

private lemma delOne {p : ℕ} [Fact p.Prime] (m : ℕ) (h : Fin 3 → ZMod p) (x : ZMod p)
    (hx : x.val < p/4) (ha : (x+h 0).val < p/4)
    (hb : (x+h 1).val < p/4) (hc : (x+h 2).val < p/4)
    (hab : (x+h 0+h 1).val < p/4) (hac : (x+h 0+h 2).val < p/4)
    (hbc : (x+h 1+h 2).val < p/4) (habc : (x+h 0+h 1+h 2).val < p/4) :
    del (atom m) h x = 1 := by
  have ea : ((x+h 0+h 1).val:ℝ) = (x+h 0).val + ((x+h 1).val:ℝ) - x.val := by
    apply eq_sub_of_add_eq; exact_mod_cast rect x (h 0) (h 1) hx ha hb hab
  have eb : ((x+h 0+h 2).val:ℝ) = (x+h 0).val + ((x+h 2).val:ℝ) - x.val := by
    apply eq_sub_of_add_eq; exact_mod_cast rect x (h 0) (h 2) hx ha hc hac
  have ec : ((x+h 1+h 2).val:ℝ) = (x+h 1).val + ((x+h 2).val:ℝ) - x.val := by
    apply eq_sub_of_add_eq; exact_mod_cast rect x (h 1) (h 2) hx hb hc hbc
  have ed : ((x+h 0+h 1+h 2).val:ℝ) = (x+h 0+h 1).val + ((x+h 0+h 2).val:ℝ) - (x+h 0).val := by
    apply eq_sub_of_add_eq; exact_mod_cast rect (x+h 0) (h 1) (h 2) ha hab hac habc
  change atom m x * star (atom m (x+h 2)) *
    star (atom m (x+h 1) * star (atom m (x+h 1+h 2))) *
    star (atom m (x+h 0) * star (atom m (x+h 0+h 2)) *
      star (atom m (x+h 0+h 1) * star (atom m (x+h 0+h 1+h 2)))) = 1
  simp only [atom,hx,ha,hb,hc,hab,hac,hbc,habc,ite_true,expDiff,ed,ea,eb,ec]
  convert (show e 0 = 1 by simp [e]) using 1
  congr 1
  ring

private lemma delUnfold {p : ℕ} [Fact p.Prime] (m : ℕ) (h : Fin 3 → ZMod p) (x : ZMod p) :
    del (atom m) h x = atom m x * star (atom m (x+h 2)) *
    star (atom m (x+h 1) * star (atom m (x+h 1+h 2))) *
    star (atom m (x+h 0) * star (atom m (x+h 0+h 2)) *
      star (atom m (x+h 0+h 1) * star (atom m (x+h 0+h 1+h 2)))) := rfl

private lemma delBit {p : ℕ} [Fact p.Prime] (m : ℕ) (h : Fin 3 → ZMod p) (x : ZMod p) :
    del (atom m) h x = 1 ∨ del (atom m) h x = 0 := by
  have fail : del (atom m) h x = 0 → del (atom m) h x = 1 ∨ del (atom m) h x = 0 := Or.inr
  by_cases a : x.val < p/4
  · by_cases b : (x+h 0).val < p/4
    · by_cases c : (x+h 1).val < p/4
      · by_cases d : (x+h 2).val < p/4
        · by_cases e : (x+h 0+h 1).val < p/4
          · by_cases f : (x+h 0+h 2).val < p/4
            · by_cases g : (x+h 1+h 2).val < p/4
              · by_cases i : (x+h 0+h 1+h 2).val < p/4
                · exact Or.inl (delOne m h x a b c d e f g i)
                · apply fail; simp [delUnfold,atom,i]
              · apply fail; simp [delUnfold,atom,g]
            · apply fail; simp [delUnfold,atom,f]
          · apply fail; simp [delUnfold,atom,e]
        · apply fail; simp [delUnfold,atom,d]
      · apply fail; simp [delUnfold,atom,c]
    · apply fail; simp [delUnfold,atom,b]
  · apply fail; simp [delUnfold,atom,a]

private lemma countGood (m p : ℕ) [Fact p.Prime] (hp : 100 ≤ p) :
    ∃ z : ℝ, (1/100:ℝ)^8 ≤ z ∧
      (((p:ℂ)^4)⁻¹ * ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, del (atom m) h x) = (z:ℂ) := by
  let B := (range (p/16)).image (fun j : ℕ => (j:ZMod p))
  have bv {x : ZMod p} (h : x ∈ B) : x.val < p/16 := by
    obtain ⟨j,hj,rfl⟩ := mem_image.mp h
    have lt := mem_range.mp hj
    rwa [ZMod.val_natCast_of_lt (show j < p by omega)]
  have bc : B.card = p/16 := by
    unfold B
    rw [card_image_of_injOn,card_range]
    intro i hi j hj e
    have a := mem_range.mp hi
    have b := mem_range.mp hj
    have v := congrArg ZMod.val e
    rwa [ZMod.val_natCast_of_lt (show i < p by omega), ZMod.val_natCast_of_lt (show j < p by omega)] at v
  let T := Fintype.piFinset (fun _ : Fin 3 => B)
  let f (x : ZMod p) (h : Fin 3 → ZMod p) := (del (atom m) h x).re
  have nonneg (x : ZMod p) (h : Fin 3 → ZMod p) : 0 ≤ f x h := by
    unfold f; rcases delBit m h x with e|e <;> simp [e]
  have good (x : ZMod p) (hx : x ∈ B) (h : Fin 3 → ZMod p) (hh : h ∈ T) : f x h = 1 := by
    have a := bv hx
    have b := bv (Fintype.mem_piFinset.mp hh 0)
    have c := bv (Fintype.mem_piFinset.mp hh 1)
    have d := bv (Fintype.mem_piFinset.mp hh 2)
    have e := ZMod.val_add_of_lt (a:=x) (b:=h 0) (by omega)
    have g := ZMod.val_add_of_lt (a:=x) (b:=h 1) (by omega)
    have i := ZMod.val_add_of_lt (a:=x) (b:=h 2) (by omega)
    have j := ZMod.val_add_of_lt (a:=x+h 0) (b:=h 1) (by omega)
    have k := ZMod.val_add_of_lt (a:=x+h 0) (b:=h 2) (by omega)
    have l := ZMod.val_add_of_lt (a:=x+h 1) (b:=h 2) (by omega)
    have r := ZMod.val_add_of_lt (a:=x+h 0+h 1) (b:=h 2) (by omega)
    unfold f
    rw [delOne m h x (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    simp
  let total := ∑ x : ZMod p, ∑ h : Fin 3 → ZMod p, f x h
  have low : ((p/16 : ℕ):ℝ)^4 ≤ total := by
    calc
      _ = ∑ _x ∈ B, ∑ _h ∈ T, (1:ℝ) := by
        simp [T,Fintype.card_piFinset,bc]
        ring
      _ = ∑ x ∈ B, ∑ h ∈ T, f x h := sum_congr rfl (fun x hx => sum_congr rfl (fun h hh => (good x hx h hh).symm))
      _ ≤ ∑ x ∈ B, ∑ h : Fin 3 → ZMod p, f x h := sum_le_sum (fun x _ =>
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun h _ _ => nonneg x h))
      _ ≤ total := sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => sum_nonneg fun h _ => nonneg x h)
  refine ⟨((p:ℝ)^4)⁻¹ * total,?_,?_⟩
  · have pp : (0:ℝ) < p := by positivity
    have ratio : (p:ℝ)/100 ≤ ((p/16 : ℕ) : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0:ℝ)<100)]
      exact_mod_cast (show p ≤ (p/16)*100 by omega)
    rw [le_inv_mul_iff₀ (by positivity)]
    exact le_trans (show (p:ℝ)^4 * (1/100:ℝ)^8 ≤ ((p:ℝ)/100)^4 by
      ring_nf; nlinarith [show 0 ≤ (p:ℝ)^4 by positivity])
      ((pow_le_pow_left₀ (by positivity) ratio 4).trans low)
  · unfold total
    push_cast
    congr 1
    refine sum_congr rfl fun x _ => sum_congr rfl fun h _ => ?_
    unfold f
    rcases delBit m h x with e|e <;> simp [e]

theorem atom_le {p : ℕ} [Fact p.Prime] (m : ℕ) (x : ZMod p) : ‖atom m x‖ ≤ 1 := by
  unfold atom
  have normE (t : ℝ) : ‖e t‖ = 1 := by simp [e,Complex.norm_exp]
  split <;> simp [normE]

theorem bound (m p n : ℕ) [Fact p.Prime] (x : Fin n → ZMod p) : ‖exampleFn m p n x‖ ≤ 1 := by
  unfold exampleFn
  rw [norm_prod]
  exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => atom_le m (x i))).trans (by simp)

theorem u3 (m p n : ℕ) [Fact p.Prime] (hp : 100 ≤ p) (_hm : 2 ≤ m) :
    let D := fun h : Fin (2+1) → (Fin n → ZMod p) => (List.ofFn h).foldr (fun u g x => g x * star (g (x+u))) (exampleFn m p n)
    ((1/100:ℝ)^n)^(2^(2+1)) ≤ ((((p:ℂ)^n)^(2+2))⁻¹ * ∑ x : (Fin n → ZMod p), ∑ h : Fin (2+1) → (Fin n → ZMod p), D h x).re := by
  intro D
  obtain ⟨z,hz,eq⟩ := countGood m p hp
  change ((1/100:ℝ)^n)^8 ≤ ((((p:ℂ)^n)^4)⁻¹ * ∑ x : Fin n → ZMod p, ∑ h : Fin 3 → Fin n → ZMod p,
      del (fun z => ∏ i, atom m (z i)) h x).re
  rw [tensor,eq,← Complex.ofReal_pow,Complex.ofReal_re,← pow_mul,Nat.mul_comm n 8,pow_mul]
  exact pow_le_pow_left₀ (by positivity) hz n
end GU
