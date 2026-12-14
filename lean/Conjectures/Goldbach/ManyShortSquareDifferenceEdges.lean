import Mathlib
import Conjectures.Goldbach.BloomMaynard2022SarkozyNoSquareDifferences

open Finset Filter

namespace ShortSquare
noncomputable section

def Free (T : Finset ℕ) : Prop :=
  ∀ a ∈ T, ∀ b ∈ T, ∀ m : ℕ, 1 ≤ m → b ≠ a + m^2

def edges (S : Finset ℕ) (H : ℕ) :=
  (S ×ˢ Icc 1 H).filter fun z => z.1 + 6*z.2^2 ∈ S

open Classical in
def good (S : Finset ℕ) (N q : ℕ) :=
  S.filter fun x => ∃ m ∈ Icc 1 N, x + 6*(q*m)^2 ∈ S

-- Average over translated progressions. For each sum y, the indices i
-- of representations y = x + 6 q² i with x a bad start avoid squares.
lemma bad_bound (S : Finset ℕ) (X N q : ℕ) (hS : S ⊆ Icc 1 (2*X))
    (hq : q*N ≤ X.sqrt.sqrt)
    (D : ℝ) (hD : ∀ T ⊆ range N, Free T → (T.card : ℝ) ≤ D) :
    ((S \ good S N q).card : ℝ)*N ≤ 8*(X:ℝ)*D := by
  classical
  let T := S \ good S N q
  let d := 6*q^2
  let F (y : ℕ) := (range N).filter fun i => ∃ x ∈ T, x + d*i = y
  have bound (y : ℕ) : ((F y).card : ℝ) ≤ D := by
    apply hD _ (filter_subset ..)
    intro a ha b hb m hm he
    obtain ⟨ha',u,hu,heu⟩ := mem_filter.mp ha
    obtain ⟨hb',v,hv,hev⟩ := mem_filter.mp hb
    have hmN : m ≤ N := by
      have := mem_range.mp hb'
      nlinarith
    have heq : v + 6*(q*m)^2 = u := by
      rw [he,mul_add] at hev
      have h : d*m^2 = 6*(q*m)^2 := by unfold d; ring
      omega
    exact (mem_sdiff.mp hv).2 (mem_filter.mpr ⟨(mem_sdiff.mp hv).1,
      m,mem_Icc.mpr ⟨hm,hmN⟩,heq.symm ▸ (mem_sdiff.mp hu).1⟩)
  have hd : d*N ≤ 6*X := by
    have hh : (q*N)^2 ≤ X := by
      rw [sq]
      exact (Nat.mul_le_mul hq hq).trans ((Nat.sqrt_le _).trans (Nat.sqrt_le_self _))
    dsimp [d]
    nlinarith [Nat.mul_le_mul_left (q^2) (show N ≤ N^2 by nlinarith)]
  have hi : (T ×ˢ range N).card ≤ ((Icc 1 (8*X)).sigma F).card := by
    apply card_le_card_of_injOn (fun z => ⟨z.1+d*z.2,z.2⟩)
    · rintro ⟨x,i⟩ hz
      obtain ⟨hx,hi⟩ := mem_product.mp hz
      have h := mem_Icc.mp (hS (mem_sdiff.mp hx).1)
      have hi' := Nat.mul_le_mul_left d (mem_range.mp hi).le
      change d*i ≤ d*N at hi'
      exact mem_sigma.mpr ⟨mem_Icc.mpr (by dsimp; omega),mem_filter.mpr ⟨hi,x,hx,rfl⟩⟩
    · rintro ⟨x,i⟩ _ ⟨z,j⟩ _ he
      obtain ⟨e,f⟩ := Sigma.mk.inj he
      have ij : i = j := eq_of_heq f
      dsimp only at e
      subst j
      exact Prod.ext (Nat.add_right_cancel e) rfl
  rw [card_product,card_range,card_sigma] at hi
  have hi' : (T.card:ℝ)*N ≤ ∑ y ∈ Icc 1 (8*X), ((F y).card:ℝ) := by exact_mod_cast hi
  refine hi'.trans ((sum_le_sum (fun y _ => bound y)).trans_eq ?_)
  simp [Nat.card_Icc]

-- Remembering m makes a counted edge determine its multiplier q.
lemma good_count (S : Finset ℕ) (H N : ℕ)
    (hg : ∀ q ∈ Icc 1 (H/N), (S.card : ℝ) ≤ 2*((good S N q).card : ℝ)) :
    (H/N : ℕ)*(S.card : ℝ) ≤ 2*(edges S H).card*(N:ℝ) := by
  classical
  let R := (Icc 1 (H/N)).sigma (good S N)
  have hs : R.card ≤ (edges S H ×ˢ Icc 1 N).card := by
    apply card_le_card_of_surjOn (fun z => ⟨z.1.2 / z.2, z.1.1⟩)
    rintro ⟨q,x⟩ hx
    obtain ⟨hq,hx⟩ := mem_sigma.mp hx
    obtain ⟨hxs,m,hm,he⟩ := mem_filter.mp hx
    obtain ⟨hq1,hq2⟩ := mem_Icc.mp hq
    obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
    have hh := (Nat.mul_le_mul hq2 hm2).trans (Nat.div_mul_le_self H N)
    refine ⟨((x,q*m),m),mem_product.mpr ⟨mem_filter.mpr ⟨mem_product.mpr
      ⟨hxs,mem_Icc.mpr ⟨Nat.mul_pos hq1 hm1,hh⟩⟩,he⟩,hm⟩,?_⟩
    simp [Nat.mul_div_cancel _ hm1]
  have h := sum_le_sum hg
  rw [← mul_sum,sum_const,nsmul_eq_mul,Nat.card_Icc,Nat.add_sub_cancel] at h
  rw [card_product,Nat.card_Icc,Nat.add_sub_cancel] at hs
  unfold R at hs
  rw [card_sigma] at hs
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (by exact_mod_cast hs) (by norm_num))

lemma choose_length {c : ℝ} (hc : 0 < c) :
    ∃ k : ℕ, 0 < k ∧ ∀ R : ℝ, ∀ᶠ X : ℕ in atTop,
      ∃ N : ℕ, 0 < N ∧ N ≤ X.sqrt.sqrt ∧
        (N:ℝ) ≤ 2 * Real.log X ^ k ∧ R * Real.log X ^ 2 ≤ (N:ℝ)^c := by
  obtain ⟨k,hk⟩ := exists_nat_gt (3/c)
  have hk' := (div_lt_iff₀ hc).mp hk
  refine ⟨k,by exact_mod_cast (lt_trans (by positivity : (0:ℝ)<3/c) hk),?_⟩
  intro R
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (isLittleO_log_rpow_rpow_atTop ((k*4:ℕ):ℝ) (show (0:ℝ)<1 by norm_num)).bound
    (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [hlog.eventually_ge_atTop (max 1 R),tendsto_natCast_atTop_atTop.eventually ht]
    with X hL hsmall
  let L := Real.log (X:ℝ)
  change max 1 R ≤ L at hL
  have h1 := (le_max_left ..).trans hL
  have h0 : 0 < L := by linarith
  let N := ⌈L^k⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr (by positivity)
  have up : (N:ℝ) ≤ 2*L^k := by
    have h := Nat.ceil_lt_add_one (pow_nonneg h0.le k)
    dsimp [N]
    linarith [one_le_pow₀ h1 (n:=k)]
  refine ⟨N,hN,?_,up,?_⟩
  · have small : L^(k*4) ≤ 1/16*(X:ℝ) := by
      simpa only [L,Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg h0.le _),abs_of_nonneg (Nat.cast_nonneg X : (0:ℝ) ≤ X)] using hsmall
    have hp : (N:ℝ)^4 ≤ X := calc
      _ ≤ (2*L^k)^4 := by gcongr
      _ = 16*L^(k*4) := by rw [pow_mul]; ring
      _ ≤ _ := by linarith
    rw [Nat.le_sqrt,Nat.le_sqrt]
    rw [show N*N*(N*N) = N^4 by ring]
    exact_mod_cast hp
  · change R*L^2 ≤ (N:ℝ)^c
    calc
      _ ≤ L*L^2 := mul_le_mul_of_nonneg_right ((le_max_right ..).trans hL) (sq_nonneg _)
      _ = L^(3:ℝ) := by rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num,Real.rpow_natCast]; ring
      _ ≤ L^((k:ℝ)*c) := Real.rpow_le_rpow_of_exponent_le h1 hk'.le
      _ = (L^k)^c := Real.rpow_natCast_mul h0.le k c
      _ ≤ _ := Real.rpow_le_rpow (by positivity) (Nat.le_ceil _) hc.le

lemma abundance (c C : ℝ) (hc : 0 < c)
    (hb : ∀ N : ℕ, 1 ≤ N → ∀ T ⊆ range N, Free T →
      (T.card:ℝ) ≤ C*(N:ℝ)^(1-c)) :
    ∃ A : ℕ, 0 < A ∧ ∀ η : ℝ, 0 < η →
      ∃ b : ℝ, 0 < b ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      ∀ S : Finset ℕ, S ⊆ Icc 1 (2*X) →
      η*(X : ℝ) ≤ (S.card : ℝ)*Real.log X^2 →
      b * (S.card : ℝ) * X.sqrt.sqrt ≤ ((edges S X.sqrt.sqrt).card : ℝ)*Real.log X^A := by
  obtain ⟨k,hk,h⟩ := choose_length hc
  refine ⟨k*2,by omega,?_⟩
  intro η hη
  obtain ⟨X₀,hX₀⟩ := eventually_atTop.mp (h (16*C/η))
  refine ⟨1/16,by norm_num,X₀,?_⟩
  intro X hX S hS hd
  obtain ⟨N,hN,hNH,hu,hcN⟩ := hX₀ X hX
  have hn : (0:ℝ) < N := by positivity
  have hp : (0:ℝ) < (N:ℝ)^c := by positivity
  have hmain : 16*C*X ≤ (S.card:ℝ)* (N:ℝ)^c := by
    calc
      _ = (16*C/η)*(η*X) := by field_simp
      _ ≤ max (16*C/η) 0 * ((S.card:ℝ)*Real.log X^2) :=
        mul_le_mul (le_max_left ..) hd (by positivity) (le_max_right ..)
      _ = (S.card:ℝ) * (max (16*C/η) 0 * Real.log X^2) := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [max_mul_of_nonneg _ _ (sq_nonneg _),zero_mul]
        exact max_le hcN hp.le
  let H := X.sqrt.sqrt
  have hg (q : ℕ) (hq : q ∈ Icc 1 (H/N)) :
      (S.card : ℝ) ≤ 2*((good S N q).card : ℝ) := by
    have hq' := (Nat.mul_le_mul_right N (mem_Icc.mp hq).2).trans (Nat.div_mul_le_self H N)
    have bad := bad_bound S X N q hS hq' _ (hb N hN)
    have htwo : 2*((S \ good S N q).card : ℝ) ≤ (S.card : ℝ) := by
      apply le_of_mul_le_mul_right _ hn
      rw [mul_assoc]
      refine (mul_le_mul_of_nonneg_left bad (by norm_num : (0:ℝ) ≤ 2)).trans ?_
      rw [Real.rpow_sub hn,Real.rpow_one]
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_right hmain hn.le,hmain]
    have hh : ((S \ good S N q).card : ℝ) + (good S N q).card = (S.card:ℝ) := by
      exact_mod_cast card_sdiff_add_card_eq_card (show good S N q ⊆ S from filter_subset ..)
    linarith
  have hr : H ≤ 2*(H/N)*N := by
    have hh := Nat.lt_mul_div_succ H hN
    have h1 : 1 ≤ H/N := (Nat.le_div_iff_mul_le hN).mpr (by simpa using hNH)
    nlinarith
  have hr' : (H:ℝ) ≤ 2*((H/N:ℕ):ℝ)*N := by exact_mod_cast hr
  let E := edges S H
  calc
    _ ≤ 1/16*(S.card:ℝ)*(2*((H/N:ℕ):ℝ)*N) := mul_le_mul_of_nonneg_left hr' (by positivity)
    _ = 1/8 * (((H/N:ℕ):ℝ) * S.card) * N := by ring
    _ ≤ 1/8 * (2 * (E.card:ℝ)*N) * N := by
      apply mul_le_mul_of_nonneg_right _ hn.le
      exact mul_le_mul_of_nonneg_left (good_count S H N hg) (by norm_num)
    _ = 1/4 * (E.card:ℝ) * (N:ℝ)^2 := by ring
    _ ≤ 1/4 * (E.card:ℝ) * (2 * Real.log X ^ k)^2 := by gcongr
    _ = _ := by rw [pow_mul]; dsimp [E,H]; ring

end
end ShortSquare

theorem Conjectures.Goldbach.ManyShortSquareDifferenceEdges : (by
  classical
  exact
    ∃ A : ℕ, 0 < A ∧ ∀ η : ℝ, 0 < η →
      ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X ≥ X₀,
      let H := Nat.sqrt (Nat.sqrt X)
      ∀ S : Finset ℕ, S ⊆ Finset.Icc 1 (2*X) →
      η*(X : ℝ) ≤ (S.card : ℝ)*Real.log X^2 →
      let E := (S ×ˢ Finset.Icc 1 H).filter fun z => z.1 + 6*z.2^2 ∈ S
      c * (S.card : ℝ) * H ≤ (E.card : ℝ)*Real.log X^A) := by
  obtain ⟨c,C,hc,hb⟩ := OAI.SquareDifference.nat_power_saving
  exact ShortSquare.abundance c C hc hb
