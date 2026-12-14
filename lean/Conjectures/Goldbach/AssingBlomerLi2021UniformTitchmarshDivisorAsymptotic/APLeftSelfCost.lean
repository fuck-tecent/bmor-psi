import Conjectures.Goldbach.FouvryIwaniec1992Tau3ApAverage18over34.GeomSelfExact
import Conjectures.Goldbach.DeshouillersIwaniec1982IncompleteKloostermanCompletion

/-!
For c not zero and divisible by P, write |c| = P d k with d = (l,|c|/P).
The square root of d in the gcd bound cancels against that in |c|, and
the number of choices of d is bounded by the divisor function of l.
-/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
namespace TDAP.Geo

private lemma sum_inv_sqrt (L : ℕ) :
    (∑ k ∈ Icc 1 L, 1 / Real.sqrt k) ≤ 2 * Real.sqrt L := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [sum_Icc_succ_top (by omega)]
    refine (add_le_add_left ih _).trans ?_
    have hp : 0 < Real.sqrt ((L+1:ℕ):ℝ) := by positivity
    rw [← le_sub_iff_add_le', div_le_iff₀ hp]
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ L by positivity),
      Real.sq_sqrt (show (0:ℝ) ≤ ((L+1:ℕ):ℝ) by positivity),
      sq_nonneg (Real.sqrt ((L+1:ℕ):ℝ) - Real.sqrt (L:ℝ)),
      Nat.cast_succ (R := ℝ) L]

private def tag (l P : ℕ) (c : ℤ) : Bool × ℕ × ℕ :=
  let d := l.gcd (c.natAbs / P)
  (decide (c < 0), d, (c.natAbs / P) / d)

private lemma tag_props {T : ℝ} {P H l : ℕ} (hT : 0 < T) (hP : 0 < P) (hl : 0 < l)
    {c : ℤ} (hc : c ∈ mods T (P*H)) :
    let a := tag l P c
    c.natAbs = P * a.2.1 * a.2.2 ∧ (c.natAbs:ℝ) ≤ 200000 * T ∧
    a.2.1 ∈ l.divisors ∧ a.2.2 ∈ Icc 1 ⌊200000*T/P⌋₊ ∧
    l.gcd c.natAbs ≤ l.gcd P * a.2.1 := by
  obtain ⟨hr,hn,hd⟩ := mem_filter.mp hc
  have hd' := (dvd_mul_right P H).trans (Int.ofNat_dvd_left.mp hd)
  have he := Nat.mul_div_cancel' hd'
  let d := l.gcd (c.natAbs / P)
  have hd₁ : d ∣ l := Nat.gcd_dvd_left _ _
  have hd₂ : d ∣ c.natAbs / P := Nat.gcd_dvd_right _ _
  have hd₀ : 0 < d := Nat.gcd_pos_of_pos_left _ hl
  have hn' := Int.natAbs_pos.mpr hn
  have hy := Nat.div_pos (Nat.le_of_dvd hn' hd') hP
  have hc' : c.natAbs = P * d * (c.natAbs / P / d) := by
    rw [mul_assoc,Nat.mul_div_cancel' hd₂,he]
  have hT' : (c.natAbs:ℝ) ≤ 200000*T := by
    have h := mem_Icc.mp hr
    have h' : c.natAbs ≤ ⌊200000*T⌋₊ := by omega
    exact (Nat.cast_le.mpr h').trans (Nat.floor_le (by positivity))
  refine ⟨hc',hT',Nat.mem_divisors.mpr ⟨hd₁,hl.ne'⟩, mem_Icc.mpr
    ⟨Nat.div_pos (Nat.le_of_dvd hy hd₂) hd₀, ?_⟩, ?_⟩
  · apply Nat.le_floor
    rw [le_div_iff₀ (by positivity), mul_comm]
    refine le_trans (b := (c.natAbs:ℝ)) ?_ hT'
    have h : P * (c.natAbs / P / d) ≤ c.natAbs :=
      (Nat.mul_le_mul_left _ (Nat.div_le_self _ _)).trans_eq he
    exact_mod_cast h
  · have h := Nat.gcd_dvd_left l c.natAbs
    apply Nat.le_of_dvd (Nat.mul_pos (Nat.gcd_pos_of_pos_left P hl) hd₀)
    apply dvd_trans _ (Nat.mul_dvd_mul (Nat.gcd_dvd_gcd_of_dvd_left P h)
      (Nat.gcd_dvd_gcd_of_dvd_left (c.natAbs / P) h))
    exact Nat.dvd_gcd_mul_gcd_iff_dvd_mul.mpr (he.symm ▸ Nat.gcd_dvd_right _ _)

private lemma one_cost {T A : ℝ} {P d k g h n : ℕ} (hT : 0 < T)
    (hP : 0 < P) (hd : 0 < d) (hk : 0 < k) (hn : n = P*d*k) (hg : g ≤ h*d)
    (ha : (n.divisors.card:ℝ) ≤ A) :
    T/n * ((n.divisors.card:ℝ) * Real.sqrt ((g:ℝ)*n)) ≤
      T*A*Real.sqrt h/Real.sqrt P * (1/Real.sqrt k) := by
  have hn' : 0 < n := hn ▸ by positivity
  have hle : (g:ℝ) ≤ (h:ℝ)*d := by exact_mod_cast hg
  calc
    _ ≤ T/n * (A * Real.sqrt (((h:ℝ)*d)*n)) := by
      have ha' := (Nat.cast_nonneg _).trans ha
      gcongr
    _ = _ := by
      rw [hn, Nat.cast_mul, Nat.cast_mul,Real.sqrt_mul (by positivity),
        Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity)]
      have hh : 0 < Real.sqrt (P:ℝ) := by positivity
      have hh' : 0 < Real.sqrt (k:ℝ) := by positivity
      field_simp
      simp only [Real.sq_sqrt (by positivity : 0 ≤ (d:ℝ)),
        Real.sq_sqrt (by positivity : 0 ≤ (k:ℝ)),Real.sq_sqrt (by positivity : 0 ≤ (P:ℝ))]
      ring

private lemma tag_sum {T : ℝ} {P H l : ℕ} (hT : 0 < T) (hP : 0 < P) (hl : 0 < l) :
    (∑ c ∈ mods T (P*H), 1/Real.sqrt (tag l P c).2.2) ≤
    2*l.divisors.card*(2*Real.sqrt (200000*T/P)) := by
  let L := ⌊200000*T/P⌋₊
  let S := mods T (P*H)
  have hi : Set.InjOn (tag l P) S := by
    intro c hc c' hc' h
    have h₁ := (tag_props hT hP hl hc).1
    have h₂ := (tag_props hT hP hl hc').1
    rw [h] at h₁
    have ha := h₁.trans h₂.symm
    have hs : decide (c < 0) = decide (c' < 0) := congrArg Prod.fst h
    by_cases hn : c < 0 <;> by_cases hn' : c' < 0 <;> simp [hn,hn'] at hs <;> omega
  have hs : S.image (tag l P) ⊆ (univ : Finset Bool) ×ˢ l.divisors ×ˢ Icc 1 L := by
    intro z hz
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hz
    obtain ⟨_,_,hd,hk,_⟩ := tag_props hT hP hl hc
    exact mem_product.mpr ⟨mem_univ _,mem_product.mpr ⟨hd,hk⟩⟩
  calc
    _ = ∑ z ∈ S.image (tag l P), 1 / Real.sqrt z.2.2 := (sum_image hi).symm
    _ ≤ ∑ z ∈ (univ : Finset Bool) ×ˢ l.divisors ×ˢ Icc 1 L, 1 / Real.sqrt z.2.2 :=
      sum_le_sum_of_subset_of_nonneg hs (by intros; positivity)
    _ = 2*l.divisors.card*(∑ k ∈ Icc 1 L, 1/Real.sqrt k) := by
      simp only [sum_product,sum_const,nsmul_eq_mul,card_univ,Fintype.card_bool,
        Nat.cast_ofNat,mul_assoc]
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left ((sum_inv_sqrt L).trans ?_) (by positivity)
      have h : (L:ℝ) ≤ 200000*T/P := Nat.floor_le (by positivity)
      gcongr

theorem left_sum_cost (ε : ℝ) (he : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : ℝ} {P H l : ℕ}, 0 < T → 0 < P → 0 < l →
      (∑ c ∈ mods T (P*H), T / |(c:ℝ)| *
        ((c.natAbs.divisors.card:ℝ) * Real.sqrt ((l.gcd c.natAbs:ℝ)*c.natAbs))) ≤
          C * ((1+T)*l)^ε * T * (Real.sqrt T * Real.sqrt (l.gcd P) / P) := by
  obtain ⟨D,hD,hτ⟩ := InverseCompletion.farey_divisors_card_le_rpow ε he
  have hD' : 0 < D := by linarith
  refine ⟨4*D^2*(200000:ℝ)^ε*Real.sqrt 200000,by positivity,?_⟩
  intro T P H l hT hP hl
  let A := D*(200000*(1+T))^ε
  let B := T*A*Real.sqrt (l.gcd P)/Real.sqrt P
  have hB : 0 ≤ B := by unfold B A; positivity
  calc
    _ ≤ ∑ c ∈ mods T (P*H), B * (1/Real.sqrt (tag l P c).2.2) := by
      refine sum_le_sum fun c hc => ?_
      obtain ⟨hn,h₁,hd,hk,hg⟩ := tag_props hT hP hl hc
      have ha : (c.natAbs:ℝ) = |(c:ℝ)| := by
        rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
      rw [← ha]
      refine one_cost hT hP (Nat.pos_of_mem_divisors hd) (mem_Icc.mp hk).1 hn hg ?_
      refine (hτ _ (Int.natAbs_pos.mpr (mem_filter.mp hc).2.1)).trans ?_
      unfold A
      have hx : (c.natAbs:ℝ) ≤ 200000*(1+T) := by linarith
      gcongr
    _ ≤ B * (2*l.divisors.card*(2*Real.sqrt (200000*T/P))) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (tag_sum hT hP hl) hB
    _ ≤ B * (2*(D*(l:ℝ)^ε)*(2*Real.sqrt (200000*T/P))) := by
      have hx := hτ l hl
      gcongr
    _ = _ := by
      unfold B A
      rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by positivity),
        Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow (by positivity) (by positivity)]
      field_simp
      rw [Real.sq_sqrt (by positivity : 0 ≤ (P:ℝ))]
      ring

end TDAP.Geo
