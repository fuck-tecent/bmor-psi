import Mathlib
import Conjectures.Goldbach.SquareShiftDensityManyCentres.Central
import Conjectures.Goldbach.SquareShiftDensityManyCentres.Main

/- The central convolution estimate is from Conjectures.Goldbach.CentralPositiveDensity.
   The square-difference estimate comes from the helper modules of
   Conjectures.Goldbach.BloomMaynard2022SarkozyNoSquareDifferences.
   Adapted module paths preserve the upstream attribution in each source. -/


namespace ManyCentres
open Finset Filter

def edges (S : Finset ℕ) (h : ℕ) : Finset ℕ :=
  S.filter fun x => x+6*h^2 ∈ S

def Free (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ m : ℕ, 1 ≤ m → b ≠ a + m^2

lemma blocks (n B d : ℕ) (hB : 1 ≤ B) (hd : (d*B)^2 ≤ n)
    (R : Finset ℕ) (hr : R ⊆ range n)
    (hf : ∀ x ∈ R, ∀ m ∈ Icc 1 B, x+6*(d*m)^2 ∉ R)
    (K : ℝ) (hk : ∀ A : Finset ℕ, A ⊆ range B → Free A → (A.card : ℝ) ≤ K) :
    (R.card : ℝ) * B ≤ 7 * n * K := by
  classical
  let q := 6*d^2
  let A := fun u : ℕ => (range B).filter fun i => ∃ x ∈ R, x+q*B=u+q*i
  have hA (u : ℕ) : ((A u).card : ℝ) ≤ K := by
    apply hk _ (filter_subset _ _)
    intro i hi j hj m hm eq
    obtain ⟨_,x,hx,hxi⟩ := mem_filter.mp hi
    obtain ⟨hj',y,hy,hyj⟩ := mem_filter.mp hj
    rw [mem_range] at hj'
    have hmB : m ≤ B := by nlinarith
    apply hf x hx m (mem_Icc.mpr ⟨hm,hmB⟩)
    rw [eq, mul_add] at hyj
    have hq : 6*(d*m)^2 = q*m^2 := by dsimp [q]; ring
    rw [hq, show x+q*m^2 = y by omega]
    exact hy
  let F := fun u => (A u).image fun i => (u,i)
  have hqB : q*B ≤ 6*n := by
    dsimp [q]
    nlinarith [Nat.mul_le_mul_left (d^2*B) hB]
  have hi : (R ×ˢ range B).card ≤ ((range (7*n)).biUnion F).card := by
    apply card_le_card_of_injOn (fun p => (p.1+q*B-q*p.2,p.2))
    · rintro ⟨x,i⟩ hx
      obtain ⟨hxr,hi⟩ := mem_product.mp hx
      have hx' := mem_range.mp (hr hxr)
      have hi' : q*i ≤ q*B := Nat.mul_le_mul_left q (mem_range.mp hi).le
      refine mem_biUnion.mpr ⟨x+q*B-q*i, mem_range.mpr (by omega), ?_⟩
      exact mem_image.mpr ⟨i, mem_filter.mpr ⟨hi,x,hxr,by omega⟩,rfl⟩
    · rintro ⟨x,i⟩ hx ⟨y,j⟩ hy h
      simp only [Prod.mk.injEq] at h
      obtain ⟨he,rfl⟩ := h
      have hi' : q*i ≤ q*B := Nat.mul_le_mul_left q (mem_range.mp (mem_product.mp hx).2).le
      exact Prod.ext (by dsimp; omega) rfl
  rw [card_product, card_range] at hi
  have hsum := hi.trans card_biUnion_le
  calc
    _ ≤ ((∑ u ∈ range (7*n), (F u).card : ℕ) : ℝ) := by exact_mod_cast hsum
    _ ≤ ∑ _u ∈ range (7*n), K := by
      push_cast
      apply sum_le_sum
      intro u _
      exact le_trans (Nat.cast_le.mpr (card_image_le (s := A u))) (hA u)
    _ = _ := by simp [nsmul_eq_mul]

lemma dilation (n B d : ℕ) (hB : 1 ≤ B) (hd : (d*B)^2 ≤ n)
    (S : Finset ℕ) (hs : S ⊆ range n)
    (K : ℝ) (hk : ∀ A : Finset ℕ, A ⊆ range B → Free A → (A.card : ℝ) ≤ K)
    (L : ℝ) (hl : 0 ≤ L) (hsmall : 14*L*K ≤ B) (hdense : (n:ℝ) ≤ L*S.card) :
    (n:ℝ) ≤ 2*L*(∑ m ∈ Icc 1 B, ((edges S (d*m)).card : ℝ)) := by
  let U := (Icc 1 B).biUnion fun m => edges S (d*m)
  let R := S \ U
  have hf : ∀ x ∈ R, ∀ m ∈ Icc 1 B, x+6*(d*m)^2 ∉ R := by
    intro x hx m hm hy
    obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hx
    exact hxU (mem_biUnion.mpr ⟨m, hm, mem_filter.mpr ⟨hxS, (mem_sdiff.mp hy).1⟩⟩)
  have hR := blocks n B d hB hd R ((sdiff_subset).trans hs) hf K hk
  have hr : 2*L*R.card ≤ (n:ℝ) := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < B by exact_mod_cast hB)
    nlinarith only [mul_le_mul_of_nonneg_left hR hl, mul_le_mul_of_nonneg_left hsmall (Nat.cast_nonneg (α := ℝ) n)]
  have hc : S.card ≤ R.card + ∑ m ∈ Icc 1 B, (edges S (d*m)).card :=
    card_le_card_sdiff_add_card.trans (Nat.add_le_add_left (card_biUnion_le (s := Icc 1 B)
      (t := fun m => edges S (d*m))) R.card)
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  push_cast at hc'
  nlinarith only [hdense, hr, mul_le_mul_of_nonneg_left hc' hl]

lemma many (n B H : ℕ) (hB : 1 ≤ B) (hh : B ≤ H) (hsq : H^2 ≤ n)
    (S : Finset ℕ) (hs : S ⊆ range n)
    (K : ℝ) (hk : ∀ A : Finset ℕ, A ⊆ range B → Free A → (A.card : ℝ) ≤ K)
    (L : ℝ) (hl : 0 ≤ L) (hsmall : 14*L*K ≤ B) (hdense : (n:ℝ) ≤ L*S.card) :
    (n:ℝ)*H ≤ 4*L*(B:ℝ)^2*(↑(∑ h ∈ Icc 1 H, (edges S h).card) : ℝ) := by
  let D := H/B
  have hd : 1 ≤ D := Nat.div_pos hh hB
  have hd' : D*B ≤ H := by rw [mul_comm]; exact Nat.mul_div_le _ _
  have hh' : (H:ℝ) ≤ 2*B*(D:ℝ) := by
    have h : H ≤ 2*B*D := by
      have he : H < B*(D+1) := Nat.lt_mul_div_succ H hB
      nlinarith
    exact_mod_cast h
  let F := fun h => ((edges S h).card:ℝ)
  have hf (m : ℕ) (hm : m ∈ Icc 1 B) :
      (∑ d ∈ Icc 1 D, F (d*m)) ≤ ∑ h ∈ Icc 1 H, F h := by
    obtain ⟨hm1,hm2⟩ := mem_Icc.mp hm
    apply sum_le_sum_of_injOn (fun d => d*m)
    · intro d _ e _ h
      exact Nat.eq_of_mul_eq_mul_right hm1 h
    · intro h hh
      obtain ⟨d,hdm,rfl⟩ := mem_image.mp hh
      obtain ⟨hd1,hd2⟩ := mem_Icc.mp hdm
      exact mem_Icc.mpr ⟨Nat.mul_pos hd1 hm1, (Nat.mul_le_mul hd2 hm2).trans hd'⟩
    · intros; exact le_rfl
    · intros; exact Nat.cast_nonneg _
  have main : (D:ℝ)*n ≤ 2*L*(B*(∑ h ∈ Icc 1 H, F h)) := by
    calc
      (D:ℝ)*n = ∑ _d ∈ Icc 1 D, (n:ℝ) := by simp [nsmul_eq_mul]
      _ ≤ ∑ d ∈ Icc 1 D, 2*L*(∑ m ∈ Icc 1 B, F (d*m)) := by
        apply sum_le_sum
        intro d h
        have hle := (Nat.mul_le_mul_right B (mem_Icc.mp h).2).trans hd'
        exact dilation n B d hB ((Nat.pow_le_pow_left hle 2).trans hsq) S hs K hk L hl hsmall hdense
      _ ≤ _ := by
        rw [← mul_sum, sum_comm]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        simpa only [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul] using sum_le_sum hf
  push_cast
  calc
    _ ≤ (n:ℝ)*(2*B*D) := mul_le_mul_of_nonneg_left hh' (by positivity)
    _ = 2*(B:ℝ)*(D*n) := by ring
    _ ≤ 2*(B:ℝ)*(2*L*(B*(∑ h ∈ Icc 1 H, F h))) := mul_le_mul_of_nonneg_left main (by positivity)
    _ = _ := by dsimp [F]; ring

end ManyCentres

namespace ManyCentres
open Finset Filter

lemma log_small (k : ℕ) : ∀ᶠ n : ℕ in atTop,
    16 * (Real.log (n:ℝ))^(k*4) ≤ (n:ℝ) := by
  have he := (isLittleO_log_rpow_rpow_atTop (↑(k*4) : ℝ)
    (show (0:ℝ)<1 by norm_num)).bound (show (0:ℝ)<1/16 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually he, eventually_ge_atTop 1] with n h hn
  have hl : 0 ≤ Real.log (n:ℝ) := Real.log_nonneg (by exact_mod_cast hn)
  simp only [Real.rpow_natCast, Real.rpow_one, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hl _), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)] at h
  linarith

lemma scale (c C a : ℝ) (hc : 0 < c) (ha : 0 < a) :
    ∃ A : ℕ, 5 < A ∧ ∀ᶠ n : ℕ in atTop,
      let l := Real.log (n:ℝ)
      2 ≤ a*l ∧ 1 ≤ l ∧ ∃ B : ℕ, 1 ≤ B ∧ B ≤ Nat.sqrt (Nat.sqrt n) ∧
        14*l^3*(C*(B:ℝ)^(1-c)) ≤ B ∧ 4*l^3*(B:ℝ)^2 ≤ l^A := by
  obtain ⟨k,hk⟩ := exists_nat_gt (4/c)
  have hk' := (div_lt_iff₀ hc).mp hk
  have ht := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  refine ⟨6+k*2,by omega,?_⟩
  filter_upwards [ht.eventually_ge_atTop 3, ht.eventually_ge_atTop (2/a),
    ht.eventually_ge_atTop (14*C), log_small k] with n hl hla hlC hn
  let l := Real.log (n:ℝ)
  change 3 ≤ l at hl
  change 2/a ≤ l at hla
  change 14*C ≤ l at hlC
  change 16*l^(k*4) ≤ (n:ℝ) at hn
  have hl1 : 1 ≤ l := by linarith
  have hl0 : 0 < l := by linarith
  let B := ⌊l^k⌋₊+1
  have hb : 1 ≤ B := Nat.succ_pos _
  have hb0 : (0:ℝ) < B := by exact_mod_cast hb
  have hb1 : l^k ≤ (B:ℝ) := by
    dsimp [B]
    push_cast
    exact (Nat.lt_floor_add_one _).le
  have hb2 : (B:ℝ) ≤ 2*l^k := by
    dsimp [B]
    push_cast
    linarith [Nat.floor_le (pow_nonneg hl0.le k), one_le_pow₀ hl1 (n:=k)]
  refine ⟨by simpa [mul_comm] using (div_le_iff₀ ha).mp hla,hl1,B,hb,?_,?_,?_⟩
  · rw [Nat.le_sqrt,Nat.le_sqrt]
    have he : (B:ℝ)^4 ≤ n := by
      calc
        _ ≤ (2*l^k)^4 := pow_le_pow_left₀ hb0.le hb2 _
        _ = 16*l^(k*4) := by rw [pow_mul]; ring
        _ ≤ _ := hn
    have he' : B^4 ≤ n := by exact_mod_cast he
    convert he' using 1
    ring
  · have hpow : 14*l^3*C ≤ (B:ℝ)^c := by
      calc
        _ ≤ l^4 := by nlinarith only [mul_le_mul_of_nonneg_right hlC (pow_nonneg hl0.le 3)]
        _ = l^(4:ℝ) := by norm_num
        _ ≤ l^((k:ℝ)*c) := Real.rpow_le_rpow_of_exponent_le hl1 hk'.le
        _ = (l^k)^c := Real.rpow_natCast_mul hl0.le k c
        _ ≤ _ := Real.rpow_le_rpow (by positivity) hb1 hc.le
    change 14*l^3*(C*(B:ℝ)^(1-c)) ≤ (B:ℝ)
    rw [Real.rpow_sub hb0, Real.rpow_one, ← mul_assoc, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : (0:ℝ) < (B:ℝ)^c)).mpr
    simpa only [mul_comm (B:ℝ)] using mul_le_mul_of_nonneg_right hpow hb0.le
  · change 4*l^3*(B:ℝ)^2 ≤ l^(6+k*2)
    calc
      _ ≤ 4*l^3*(2*l^k)^2 := by gcongr
      _ = 16*l^3*(l^k)^2 := by ring
      _ ≤ l^6*(l^k)^2 := by
        have hp : 16 ≤ l^3 := by linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hl 3]
        rw [show l^6 = l^3*l^3 by ring]
        gcongr
      _ = _ := by rw [pow_add, pow_mul]

end ManyCentres

namespace ManyCentres
open Finset Filter

noncomputable def weight (p : ℕ) := if p.Prime then Real.log (p:ℝ) else 0
noncomputable def central (n : ℕ) :=
  ∑ p ∈ (range (n+1)).filter (fun p => n≤3*p ∧ 3*p≤2*n), weight p*weight (n-p)

def support (n : ℕ) := (Icc 1 (n-1)).filter fun x => x.Prime ∧ (n-x).Prime

lemma support_sub (n : ℕ) : support n ⊆ range n := by
  intro p hp
  obtain ⟨h1,h2⟩ := mem_Icc.mp (mem_filter.mp hp).1
  exact mem_range.mpr (by omega)

lemma central_bound (n : ℕ) : central n ≤ Real.log (n:ℝ)^2 * (support n).card := by
  let I := (range (n+1)).filter (fun p => n≤3*p ∧ 3*p≤2*n)
  have prod (p : ℕ) (hp : p ∈ I) :
      weight p * weight (n-p) ≤ if p ∈ support n then Real.log (n:ℝ)^2 else 0 := by
    have h : p ≤ n := Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp hp).1)
    by_cases h1 : p.Prime
    · by_cases h2 : (n-p).Prime
      · have h3 := h1.two_le
        have h4 := h2.two_le
        have hp' : p ∈ support n := mem_filter.mpr ⟨mem_Icc.mpr (by omega),h1,h2⟩
        simp only [weight, ite_eq_left h1, ite_eq_left h2, ite_eq_left hp', sq]
        have hp1 : (1:ℝ) ≤ p := by exact_mod_cast h1.one_lt.le
        have hp2 : (1:ℝ) ≤ (↑(n-p):ℝ) := by exact_mod_cast h2.one_lt.le
        have hp3 : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        exact mul_le_mul (Real.log_le_log (by linarith) (by exact_mod_cast h))
          (Real.log_le_log (by linarith) (by exact_mod_cast Nat.sub_le n p))
          (Real.log_nonneg hp2) (Real.log_nonneg hp3)
      · simp [weight,h2,support]
    · simp [weight,h1,support]
  calc
    central n ≤ ∑ p ∈ I, if p ∈ support n then Real.log (n:ℝ)^2 else 0 := sum_le_sum prod
    _ = ((I.filter fun p => p ∈ support n).card : ℝ)*Real.log (n:ℝ)^2 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card
        (fun _ hx => (mem_filter.mp hx).2))) (sq_nonneg _)

def steps (n : ℕ) := Nat.sqrt (Nat.sqrt n)
def pairs (n : ℕ) := ∑ h ∈ Icc 1 (steps n), (edges (support n) h).card

lemma dense (a : ℝ) (X n : ℕ) (hn : n ≤ 2*X)
    (hcen : a*X ≤ central n) (hl : 2 ≤ a*Real.log (n:ℝ)) (hl' : 1 ≤ Real.log (n:ℝ)) :
    (n:ℝ) ≤ Real.log (n:ℝ)^3*(support n).card := by
  have hn' : (n:ℝ) ≤ 2*X := by exact_mod_cast hn
  have hl0 := zero_le_one.trans hl'
  calc
    (n:ℝ) ≤ 2*X := hn'
    _ ≤ a*Real.log (n:ℝ)*X := mul_le_mul_of_nonneg_right hl (by positivity)
    _ = Real.log (n:ℝ)*(a*X) := by ring
    _ ≤ Real.log (n:ℝ)*(Real.log (n:ℝ)^2*(support n).card) :=
      mul_le_mul_of_nonneg_left (hcen.trans (central_bound n)) hl0
    _ = _ := by ring

end ManyCentres

namespace ManyCentres
open Finset Filter

lemma conclude (power : ∃ c C : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
    ∀ A : Finset ℕ, A ⊆ range N → Free A → (A.card : ℝ) ≤ C*(N:ℝ)^(1-c)) :
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, 5 < A ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤ (((Ioc X (2*X)).filter fun (n : ℕ) =>
        Even n ∧ (n : ℝ) * (steps n : ℝ) ≤ (Real.log (n : ℝ))^A * (pairs n : ℝ)).card : ℝ) := by
  classical
  obtain ⟨c,C,hc,hpow⟩ := power
  obtain ⟨a,b,ha,hb,X₁,hden⟩ := Conjectures.Goldbach.CentralPositiveDensity
  obtain ⟨A,hA,hsc⟩ := scale c C a hc ha
  obtain ⟨X₂,hX₂⟩ := eventually_atTop.mp hsc
  obtain ⟨X₃,hX₃⟩ := exists_nat_gt (2/b)
  refine ⟨b/2, by positivity, A,hA,max 4 (max X₁ (max X₂ X₃)), le_max_left ..,?_⟩
  intro X hX
  obtain ⟨_,hX1,hX2,hX3⟩ := (show 4 ≤ X ∧ X₁ ≤ X ∧ X₂ ≤ X ∧ X₃ ≤ X by
    simpa only [max_le_iff] using hX)
  have hbig : 2 ≤ b*(X:ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hb).mp (hX₃.le.trans (Nat.cast_le.mpr hX3))
  let U := ((Icc X (2*X)).filter Even).filter fun n => a*(X:ℝ) ≤ central n
  let V := (Ioc X (2*X)).filter fun (n : ℕ) => Even n ∧
    (n:ℝ)*steps n ≤ Real.log (n:ℝ)^A * pairs n
  have hU : b*(X:ℝ) ≤ U.card := hden X hX1
  have hsub : U ⊆ V ∪ {X} := by
    intro n hn
    obtain ⟨hn,hcen⟩ := mem_filter.mp hn
    obtain ⟨hn,hev⟩ := mem_filter.mp hn
    obtain ⟨hl,hu⟩ := mem_Icc.mp hn
    rcases eq_or_lt_of_le hl with heq|hlt
    · exact mem_union_right _ (mem_singleton.mpr heq.symm)
    refine mem_union_left _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hlt,hu⟩,hev,?_⟩)
    obtain ⟨haL,hL,B,hB,hh,hsmall,hfinal⟩ := hX₂ n (hX2.trans hl)
    have hd := dense a X n hu hcen haL hL
    have hsq : (steps n)^2 ≤ n := by
      rw [sq]
      exact (Nat.sqrt_le (Nat.sqrt n)).trans (Nat.sqrt_le_self n)
    have hl0 := zero_le_one.trans hL
    have hm := many n B (steps n) hB hh hsq (support n) (support_sub n)
      _ (hpow B hB) _ (pow_nonneg hl0 3) hsmall hd
    exact hm.trans (mul_le_mul_of_nonneg_right hfinal (Nat.cast_nonneg _))
  have hsize : U.card ≤ V.card + 1 := by
    simpa only [card_singleton] using (card_le_card hsub).trans (card_union_le V {X})
  have hsize' : (U.card:ℝ) ≤ (V.card:ℝ)+1 := by exact_mod_cast hsize
  change b/2*(X:ℝ) ≤ V.card
  linarith

end ManyCentres

theorem Conjectures.Goldbach.SquareShiftDensityManyCentres : (by
  classical
  exact
    let H := fun n : ℕ => Nat.sqrt (Nat.sqrt n)
    let T := fun n : ℕ =>
      let S := (Finset.Icc 1 (n-1)).filter fun x => x.Prime ∧ (n-x).Prime
      ∑ h ∈ Finset.Icc 1 (H n), (S.filter fun x => x + 6*h^2 ∈ S).card
    ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, 5 < A ∧ ∃ X₀ : ℕ, 4 ≤ X₀ ∧
      ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) ≤ (((Finset.Ioc X (2*X)).filter fun (n : ℕ) =>
        Even n ∧ (n : ℝ) * (H n : ℝ) ≤ (Real.log (n : ℝ))^A * (T n : ℝ)).card : ℝ)) := by
  exact ManyCentres.conclude OAI.SquareDifference.nat_power_saving
