import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomEWeights

/-!
Multiplicity of frequency collisions. Fix denominators x,y and let
g = gcd(x,y). For a fixed signed difference, h g has a prescribed
residue modulo x, so its integer quotient by x recovers both indices.
At zero difference the quotient is strictly positive.
-/

noncomputable section
open Finset
namespace Dwork.Tau.Mean.Geom.Collisions

def denoms (U : ℕ) : Finset (ℕ × ℕ) := Ioc (U/2) U ×ˢ Ioc (U/2) U
def divisors (U r : ℕ) := (denoms U).filter (fun p => p.1 * p.2 = r)
def diff (a : ℤ) (p z : ℕ × ℕ) : ℤ := a * ((z.1 : ℤ) * p.2 - z.2 * p.1)
def hits (a : ℤ) (H : ℕ) (p : ℕ × ℕ) (n : ℤ) :=
  (Icc 1 H ×ˢ Icc 1 H).filter (fun z => diff a p z = n)

variable {a n : ℤ} {U H r : ℕ} {p z z' : ℕ × ℕ}

lemma upper (h : p ∈ denoms U) : U / 2 < p.1 ∧ p.1 ≤ U :=
  mem_Ioc.mp (mem_product.mp h).1

lemma left_pos (h : p ∈ denoms U) : 0 < p.1 :=
  Nat.zero_lt_of_lt (upper h).1

lemma mem_hits (h : z ∈ hits a H p n) :
    (1 ≤ z.1 ∧ z.1 ≤ H) ∧ diff a p z = n :=
  ⟨mem_Icc.mp (mem_product.mp (mem_filter.mp h).1).1, (mem_filter.mp h).2⟩

private lemma residue (ha : a ≠ 0) (h : diff a p z = diff a p z') :
    (z.1 * p.1.gcd p.2) % p.1 = (z'.1 * p.1.gcd p.2) % p.1 := by
  have he := mul_left_cancel₀ ha h
  have ht := congrArg (fun b : ℤ => (b : ZMod p.1)) he
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast,
    ZMod.natCast_self, mul_zero, sub_zero] at ht
  rw [← ZMod.natCast_eq_natCast_iff', Nat.cast_mul, Nat.cast_mul, Nat.gcd_comm,
    ← CharP.intCast_mul_natCast_gcdA_eq_gcd p.2, ← mul_assoc, ← mul_assoc, ht]

private lemma index_inj (ha : a ≠ 0) (hp : p ∈ denoms U) (n : ℤ) :
    Set.InjOn (fun z : ℕ × ℕ => z.1 * p.1.gcd p.2 / p.1) (hits a H p n) := by
  intro z hz z' hz' hh
  dsimp only at hh
  have he := (mem_hits hz).2.trans (mem_hits hz').2.symm
  have h₁ := residue ha he
  have h₂ : z.1 * p.1.gcd p.2 = z'.1 * p.1.gcd p.2 := calc
    _ = _ := (Nat.mod_add_div _ p.1).symm
    _ = _ := by rw [h₁, hh, Nat.mod_add_div]
  have h₃ := Nat.mul_right_cancel (Nat.gcd_pos_of_pos_left p.2 (left_pos hp)) h₂
  refine Prod.ext h₃ ?_
  have h₄ := mul_left_cancel₀ ha he
  rw [h₃] at h₄
  have h₅ : z.2 * p.1 = z'.2 * p.1 := by exact_mod_cast (sub_right_inj.mp h₄)
  exact Nat.mul_right_cancel (left_pos hp) h₅

lemma hits_le (ha : a ≠ 0) (hp : p ∈ denoms U) (hH : H ≤ U) (n : ℤ) :
    (hits a H p n).card ≤ 2 * p.1.gcd p.2 := by
  have hx := (upper hp).1
  have hg := Nat.gcd_pos_of_pos_left p.2 (left_pos hp)
  refine (card_le_card_of_injOn _ ?_ (index_inj ha hp n)).trans (card_range _).le
  intro z hz
  have hh := (mem_hits hz).1.2
  apply mem_range.mpr
  rw [Nat.div_lt_iff_lt_mul (left_pos hp)]
  exact (Nat.mul_lt_mul_of_pos_right (by omega : z.1 < 2 * p.1) hg).trans_eq (by ring)

lemma hits_zero (ha : a ≠ 0) (hp : p ∈ denoms U) (H : ℕ) :
    U * (hits a H p 0).card ≤ 2 * H * p.1.gcd p.2 := by
  have hx := (upper hp).1
  have hg := Nat.gcd_pos_of_pos_left p.2 (left_pos hp)
  have hcard : (hits a H p 0).card ≤ H * p.1.gcd p.2 / p.1 := by
    refine (card_le_card_of_injOn _ ?_ (index_inj ha hp 0)).trans
      (show (Ioc 0 (H * p.1.gcd p.2 / p.1)).card ≤ _ by rw [Nat.card_Ioc,Nat.sub_zero])
    intro z hz
    obtain ⟨⟨hl,hh⟩,he⟩ := mem_hits hz
    refine mem_Ioc.mpr ⟨?_, Nat.div_le_div_right (Nat.mul_le_mul_right _ hh)⟩
    have hmod := residue (z' := (0,0)) ha (he.trans (by simp [diff]))
    simp only [zero_mul, Nat.zero_mod] at hmod
    have e := Nat.mod_add_div (z.1 * p.1.gcd p.2) p.1
    rw [hmod, zero_add] at e
    have hpos := Nat.mul_pos hl hg
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero] at e
    omega
  calc
    _ ≤ 2 * p.1 * (H * p.1.gcd p.2 / p.1) := Nat.mul_le_mul (by omega) hcard
    _ ≤ _ := by
      rw [mul_assoc 2 p.1]
      exact (Nat.mul_le_mul_left 2 (Nat.mul_div_le _ _)).trans_eq (by ring)

lemma sum_hits_le (a : ℤ) (H : ℕ) (p : ℕ × ℕ) (N : Finset ℤ) :
    (∑ n ∈ N, (hits a H p n).card) ≤ H ^ 2 := by
  let S := Icc 1 H ×ˢ Icc 1 H
  have he := sum_fiberwise_eq_sum_filter S N (diff a p) (fun _ => (1 : ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at he
  exact he.le.trans ((card_filter_le _ _).trans_eq (by
    rw [show S = Icc 1 H ×ˢ Icc 1 H from rfl, card_product, Nat.card_Icc,
      Nat.add_sub_cancel, sq]))

lemma sum_hits_sq (ha : a ≠ 0) (hp : p ∈ denoms U) (hH : H ≤ U) (N : Finset ℤ) :
    (∑ n ∈ N, (hits a H p n).card ^ 2) ≤ 2 * p.1.gcd p.2 * H ^ 2 := by
  calc
    _ ≤ ∑ n ∈ N, 2 * p.1.gcd p.2 * (hits a H p n).card := by
      refine sum_le_sum fun n _ => ?_
      rw [sq]
      exact Nat.mul_le_mul_right _ (hits_le ha hp hH n)
    _ ≤ _ := by rw [← mul_sum]; exact Nat.mul_le_mul_left _ (sum_hits_le _ _ _ _)

lemma card_divisors (hr : r ∈ rows U) :
    (divisors U r).card ≤ r.divisors.card := by
  have hr₀ : 0 < r := (mem_Icc.mp (mem_filter.mp hr).1).1
  refine card_le_card_of_injOn Prod.fst ?_ ?_
  · intro p hp
    exact Nat.mem_divisors.mpr ⟨⟨p.2,(mem_filter.mp hp).2.symm⟩,hr₀.ne'⟩
  · intro p hp q hq he
    have h := (mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm
    rw [← he] at h
    exact Prod.ext he (Nat.mul_left_cancel (left_pos (mem_filter.mp hp).1) h)

lemma sum_divisors (U : ℕ) (f : ℕ × ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) :
    (∑ r ∈ rows U, ∑ p ∈ divisors U r, f p) ≤ ∑ p ∈ denoms U, f p := by
  unfold divisors
  rw [sum_fiberwise_eq_sum_filter]
  exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => hf p)

lemma card_fibre_le (a : ℤ) (U H r : ℕ) (n : ℤ) :
    (fibre a U H r n).card ≤ ∑ p ∈ divisors U r, (hits a H p n).card := by
  let e := fun z : (ℕ × ℕ) × (ℕ × ℕ) =>
    (⟨(z.1.2,z.2.2), (z.1.1,z.2.1)⟩ : Σ _p : ℕ × ℕ, ℕ × ℕ)
  rw [← card_sigma (σ := fun _ : ℕ × ℕ => ℕ × ℕ) _ (fun p => hits a H p n)]
  refine card_le_card_of_injOn e ?_ ?_
  · intro z hz
    obtain ⟨hp,hr,hn⟩ := mem_filter.mp hz
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨hh,hx⟩ := mem_product.mp h₁
    obtain ⟨hk,hy⟩ := mem_product.mp h₂
    exact mem_sigma.mpr ⟨mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hr⟩,
      mem_filter.mpr ⟨mem_product.mpr ⟨hh,hk⟩,hn⟩⟩
  · intro z _ z' _ he
    have h₁ := congrArg Sigma.fst he
    have h₂ := congrArg (fun z : Σ _p : ℕ × ℕ, ℕ × ℕ => z.2) he
    obtain ⟨hx,hy⟩ := Prod.mk.inj h₁
    obtain ⟨hh,hk⟩ := Prod.mk.inj h₂
    exact Prod.ext (Prod.ext hh hx) (Prod.ext hk hy)

private lemma multiples_cost (U d : ℕ) :
    (∑ y ∈ Ioc (U / 2) U, if d ∣ y then d else 0) ≤ U := by
  have hc : ((Ioc (U / 2) U).filter (fun y => d ∣ y)).card ≤ U / d := by
    refine (card_le_card_of_injOn (fun y => y / d) ?_ ?_).trans
      (show (Ioc 0 (U / d)).card ≤ _ by rw [Nat.card_Ioc, Nat.sub_zero])
    · intro y hy
      obtain ⟨hy,hd⟩ := mem_filter.mp hy
      obtain ⟨hy₁,hy₂⟩ := mem_Ioc.mp hy
      refine mem_Ioc.mpr ⟨?_,Nat.div_le_div_right hy₂⟩
      by_contra! h
      have h₁ := Nat.div_mul_cancel hd
      rw [Nat.eq_zero_of_le_zero h,zero_mul] at h₁
      omega
    · intro y hy y' hy' he
      dsimp only at he
      have h₁ := Nat.div_mul_cancel (mem_filter.mp hy).2
      rw [he, Nat.div_mul_cancel (mem_filter.mp hy').2] at h₁
      exact h₁.symm
  rw [← sum_filter, sum_const, smul_eq_mul, mul_comm]
  exact (Nat.mul_le_mul_left d hc).trans (Nat.mul_div_le U d)

private lemma sum_one_gcd {x : ℕ} (hx : 0 < x) (U : ℕ) :
    (∑ y ∈ Ioc (U / 2) U, x.gcd y) ≤ x.divisors.card * U := by
  calc
    _ ≤ ∑ y ∈ Ioc (U / 2) U, ∑ d ∈ x.divisors, if d ∣ y then d else 0 := by
      apply sum_le_sum
      intro y _
      have hd : x.gcd y ∈ x.divisors := Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left x y,hx.ne'⟩
      exact le_trans (le_of_eq (ite_eq_left (Nat.gcd_dvd_right x y)).symm)
        (single_le_sum (f := fun d => if d ∣ y then d else 0) (fun _ _ => Nat.zero_le _) hd)
    _ ≤ _ := by
      rw [sum_comm]
      simpa only [smul_eq_mul] using sum_le_card_nsmul x.divisors
        (fun d => ∑ y ∈ Ioc (U / 2) U, if d ∣ y then d else 0) U
        (fun d _ => multiples_cost U d)

lemma sum_gcd {D : ℝ} (hD : 0 ≤ D)
    (hdiv : ∀ n : ℕ, 1 ≤ n → n ≤ U ^ 2 → (n.divisors.card : ℝ) ≤ D) :
    (∑ p ∈ denoms U, (p.1.gcd p.2 : ℝ)) ≤ D * (U : ℝ) ^ 2 := by
  rw [denoms, sum_product]
  have hc : ((Ioc (U / 2) U).card : ℝ) ≤ U := by
    rw [Nat.card_Ioc]
    exact_mod_cast Nat.sub_le _ _
  calc
    _ ≤ ∑ _ ∈ Ioc (U / 2) U, D * U := by
      apply sum_le_sum
      intro x hx
      obtain ⟨hx₁,hx₂⟩ := mem_Ioc.mp hx
      have hp := Nat.zero_lt_of_lt hx₁
      have hd := hdiv x hp (hx₂.trans (Nat.le_self_pow (by decide) _))
      exact le_trans (by exact_mod_cast sum_one_gcd hp U)
        (mul_le_mul_of_nonneg_right hd (by positivity))
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right hc (by positivity)).trans_eq (by ring)

end Dwork.Tau.Mean.Geom.Collisions
