import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpPrimeBounds
import Conjectures.Goldbach.Fkm2015TernaryDivisor12over23And9over17.AmpWeights

/-!
The common-modulus exceptional pair. The first congruence lifts to an
integer equality by the shortness of the frequency band. If the two prime
factors differ, both frequencies must share one integral quotient. The
omission of zero ensures that this smaller band costs at most 4T/L even
when T is much smaller than L.
-/
noncomputable section
namespace Dwork.FKM
open Finset

variable {p : ℕ} [Fact p.Prime] {Cs : Finset AmpPrime} {Ls : Finset ℕ}
  {C L M T : ℝ} {D : ℕ} {a : ZMod p} {s : ℤ} {c : AmpPrime} {l l' : ℕ} {k k' : ℤ}

namespace Diag

lemma card_band {U : ℝ} (hU : 0 ≤ U) : ((bandNZ U).card:ℝ) ≤ 4*U := by
  have hz : (0 : ℤ) ∈ band U := by simp [band]
  have hc : (bandNZ U).card = 2 * ⌊2*U⌋₊ := by
    rw [bandNZ, card_erase_of_mem hz, band, Int.card_Icc]
    omega
  rw [hc, Nat.cast_mul, Nat.cast_ofNat]
  linarith [Nat.floor_le (show 0 ≤ 2*U by positivity)]

section Counting
variable (hT : 0 < T) (hLT : 8 * L * T < p)
  (hLs : ∀ l ∈ Ls, l.Prime ∧ L ≤ (l:ℝ) ∧ (l:ℝ) ≤ 2*L) (hL : 0 < L)
include hT hLT hLs

private lemma lift_prod (hl : l ∈ Ls) (hk : k ∈ bandNZ T) :
    ((k:ZMod p) * (l:ZMod p)).valMinAbs = k * (l:ℤ) := by
  have hb := (mem_band hT).mp (mem_erase.mp hk).2
  have he : |(k:ℝ) * (l:ℝ)| ≤ 2 * T * (2 * L) := by
    rw [abs_mul, abs_of_nonneg (a := (l:ℝ)) (show (0:ℝ) ≤ l from Nat.cast_nonneg _)]
    exact mul_le_mul hb (hLs l hl).2.2 (by positivity) (by positivity)
  have he' := abs_le.mp he
  refine (ZMod.valMinAbs_spec _ _).mpr ⟨by push_cast; rfl,?_,?_⟩
  · exact_mod_cast (show -(p:ℝ) < ((k:ℝ) * l) * 2 by linarith [hLT])
  · exact_mod_cast (show ((k:ℝ) * l) * 2 ≤ p by linarith [hLT])

include hL
private lemma common (hl : l ∈ Ls) (hl' : l' ∈ Ls) (hk : k ∈ bandNZ T)
    (hk' : k' ∈ bandNZ T) (he : (k:ZMod p)*l' = (k':ZMod p)*l) :
    (l=l' ∧ k=k') ∨ ∃ d ∈ bandNZ (T/L), k = l*d ∧ k' = l'*d := by
  have eq : k * (l':ℤ) = k' * (l:ℤ) := by
    rw [← lift_prod hT hLT hLs hl' hk, ← lift_prod hT hLT hLs hl hk', he]
  have hlp := (hLs l hl).1
  have hn : (l:ℤ) ≠ 0 := by exact_mod_cast hlp.ne_zero
  by_cases hll : l = l'
  · subst l'
    exact .inl ⟨rfl, mul_right_cancel₀ hn eq⟩
  right
  have hnl : ¬ (l:ℤ) ∣ (l':ℤ) := by
    rw [Int.natCast_dvd_natCast, Nat.prime_dvd_prime_iff_eq hlp (hLs l' hl').1]
    exact hll
  have hd : (l:ℤ) ∣ k := ((Nat.prime_iff_prime_int.mp hlp).dvd_or_dvd
    (show (l:ℤ) ∣ k * (l':ℤ) by rw [eq]; exact dvd_mul_left _ _)).resolve_right hnl
  obtain ⟨d,hd⟩ := hd
  have he' : k' = (l':ℤ) * d := by
    apply mul_right_cancel₀ hn
    rw [← eq, hd]
    ring
  refine ⟨d, mem_erase.mpr ⟨?_, ?_⟩, hd, he'⟩
  · intro hz
    exact (mem_erase.mp hk).1 (by rw [hd, hz, mul_zero])
  have hbd := (mem_band hT).mp (mem_erase.mp hk).2
  rw [hd, Int.cast_mul, Int.cast_natCast, abs_mul, abs_of_nonneg (Nat.cast_nonneg l)] at hbd
  rw [mem_band (div_pos hT hL), ← mul_div_assoc, le_div_iff₀ hL, mul_comm]
  exact (mul_le_mul_of_nonneg_right (hLs l hl).2.1 (abs_nonneg _)).trans hbd

/-- Uniform pair count, also for a nonempty very short frequency band. -/
theorem count_short :
    ((((Ls ×ˢ bandNZ T) ×ˢ (Ls ×ˢ bandNZ T)).filter fun z =>
      (z.1.2:ZMod p)*z.2.1 = (z.2.2:ZMod p)*z.1.1).card:ℝ) ≤ 48 * L * T := by
  let E := (Ls ×ˢ bandNZ T).image (fun x => (x,x))
  let F := (Ls ×ˢ Ls ×ˢ bandNZ (T/L)).image
    (fun z => ((z.1, (z.1:ℤ)*z.2.2), (z.2.1, (z.2.1:ℤ)*z.2.2)))
  have hs : (((Ls ×ˢ bandNZ T) ×ˢ (Ls ×ˢ bandNZ T)).filter fun z =>
      (z.1.2:ZMod p)*z.2.1 = (z.2.2:ZMod p)*z.1.1) ⊆ E ∪ F := by
    rintro ⟨⟨l,k⟩,l',k'⟩ hz
    simp only [mem_filter, mem_product] at hz
    obtain ⟨⟨⟨hl,hk⟩,hl',hk'⟩,he⟩ := hz
    rcases common hT hLT hLs hL hl hl' hk hk' he with ⟨rfl,rfl⟩|⟨d,hd,rfl,rfl⟩
    · exact mem_union_left _ (mem_image.mpr ⟨(l,k),mem_product.mpr ⟨hl,hk⟩,rfl⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨(l,l',d),
        mem_product.mpr ⟨hl,mem_product.mpr ⟨hl',hd⟩⟩,rfl⟩)
  have he : E.card ≤ (Ls ×ˢ bandNZ T).card := card_image_le
  have hf : F.card ≤ (Ls ×ˢ Ls ×ˢ bandNZ (T/L)).card := card_image_le
  refine (Nat.cast_le.mpr ((card_le_card hs).trans ((card_union_le E F).trans
    (Nat.add_le_add he hf)))).trans ?_
  simp only [card_product, Nat.cast_add, Nat.cast_mul]
  have cardLp : (Ls.card:ℝ) ≤ 3*L := by
    have sub : Ls ⊆ Icc 1 ⌊2*L⌋₊ := fun l hl =>
      mem_Icc.mpr ⟨(hLs l hl).1.pos, Nat.le_floor (hLs l hl).2.2⟩
    have hle := card_le_card sub
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hle
    exact (Nat.cast_le.mpr hle).trans
      ((Nat.floor_le (show 0 ≤ 2*L by positivity)).trans (by linarith))
  have hA := mul_le_mul cardLp (card_band hT.le)
    (Nat.cast_nonneg _) (by positivity)
  have hB := mul_le_mul cardLp (mul_le_mul cardLp (card_band (div_pos hT hL).le)
    (Nat.cast_nonneg _) (by positivity)) (by positivity) (by positivity)
  refine (add_le_add hA hB).trans ?_
  field_simp
  exact le_of_eq (by ring)


end Counting

variable (h : AmpRange p Cs Ls C L M T D)
include h

theorem count :
    ((((Ls ×ˢ bandNZ T) ×ˢ (Ls ×ˢ bandNZ T)).filter fun z =>
      (z.1.2:ZMod p)*z.2.1 = (z.2.2:ZMod p)*z.1.1).card:ℝ) ≤ 48 * L * T :=
  count_short (zero_lt_one.trans_le h.hT) h.hLT h.hl (zero_lt_one.trans_le h.hL)

private def term (a : ZMod p) (s : ℤ) (M : ℝ) (c : AmpPrime) (x y : ℕ × ℤ)
    (u v : ℤ) : ℝ :=
  let i : AmpIndex := ⟨c,x.1,x.2,u⟩
  let j : AmpIndex := ⟨c,y.1,y.2,v⟩
  if (ampU a s i * (y.1:ZMod p) = ampU a s j * (x.1:ZMod p) ∧
      ampU a s i * ampJ p s j = ampU a s j * ampJ p s i) ∧ ampX p s i = ampX p s j then
    ampW p M i * ampW p M j else 0

private lemma inner (ha : a ≠ 0) (hs : |s| = 1) (hc : c ∈ Cs)
    {x y : ℕ × ℤ} (hx : x ∈ Ls ×ˢ bandNZ T) (hy : y ∈ Ls ×ˢ bandNZ T) (u : ℤ) :
    (∑ v ∈ jset c.val D, term a s M c x y u v) ≤
      ‖twHat ((p:ℝ)*c.val) (4*M) 0 (-u)‖ * (120*M) := by
  let : Fact c.val.Prime := ⟨c.property⟩
  simp only [term, ampW]
  rw [← sum_filter, ← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
  refine weights_both h.hM (h.hD c hc).2 (h.p_ne_c hc) (h.l_ne_c (mem_product.mp hy).1 hc)
    (fun _ hv => mem_filter.mp (mem_filter.mp hv).1)
    (x := (x.1:ZMod c.val) / ((p:ZMod c.val) * (u:ZMod c.val))) ?_
    (r := (y.2:ZMod p) * (u:ZMod p) / (x.2:ZMod p)) ?_
  · intro v hv
    exact mul_left_cancel₀ (amp_sign_ne c.val hs) (mem_filter.mp hv).2.2.symm
  · intro v hv
    rw [eq_div_iff (h.k_ne_p (mem_product.mp hx).2)]
    have hn := amp_sign_ne p hs
    have hn' := h.c_ne_p hc
    apply mul_left_cancel₀ (mul_ne_zero
      (mul_ne_zero (mul_ne_zero hn (pow_ne_zero 2 hn')) ha) (mul_ne_zero hn hn'))
    have he := (mem_filter.mp hv).2.1.2
    simp only [ampU, ampJ] at he
    convert he using 1 <;> ring

private lemma pair (ha : a ≠ 0) (hs : |s| = 1) (hc : c ∈ Cs)
    {x y : ℕ × ℤ} (hx : x ∈ Ls ×ˢ bandNZ T) (hy : y ∈ Ls ×ˢ bandNZ T) :
    (∑ u ∈ jset c.val D, ∑ v ∈ jset c.val D, term a s M c x y u v) ≤
      if (x.2:ZMod p) * y.1 = (y.2:ZMod p) * x.1 then
        80 * p * C * (1 + Real.log D) * (120*M) else 0 := by
  split_ifs with he
  · let : Fact c.val.Prime := ⟨c.property⟩
    refine (sum_le_sum fun u _ => inner h ha hs hc hx hy u).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right
      (weights_all h.hM (h.hc c hc).2 (h.hD c hc).1 (fun _ h' => mem_filter.mp h'))
      (mul_nonneg (by norm_num) (zero_le_one.trans h.hM))
  · apply sum_nonpos
    intro u _
    apply sum_nonpos
    intro v _
    simp only [term]
    split
    · next hw =>
      exfalso
      apply he
      apply mul_left_cancel₀ (mul_ne_zero (mul_ne_zero (amp_sign_ne p hs)
        (pow_ne_zero 2 (h.c_ne_p hc))) ha)
      simpa only [ampU,mul_assoc] using hw.1.1
    · exact le_rfl

end Diag

theorem amp_diag (h : AmpRange p Cs Ls C L M T D) (ha : a ≠ 0) (hs : |s|=1) (hc : c ∈ Cs) :
    (∑ i ∈ Ls ×ˢ (bandNZ T ×ˢ jset c.val D), ∑ j ∈ Ls ×ˢ (bandNZ T ×ˢ jset c.val D),
      if (ampU a s ⟨c,i⟩ * (j.1:ZMod p) = ampU a s ⟨c,j⟩ * (i.1:ZMod p) ∧
          ampU a s ⟨c,i⟩ * ampJ p s ⟨c,j⟩ = ampU a s ⟨c,j⟩ * ampJ p s ⟨c,i⟩) ∧
          ampX p s ⟨c,i⟩ = ampX p s ⟨c,j⟩ then
        ampW p M ⟨c,i⟩ * ampW p M ⟨c,j⟩ else 0) ≤
      10^8 * L*T * p*C * M * (1+Real.log D) := by
  let S := Ls ×ˢ bandNZ T
  let J := jset c.val D
  let B := 80 * (p:ℝ) * C * (1 + Real.log D) * (120*M)
  have hC := zero_lt_one.trans_le h.hC
  have hM := zero_lt_one.trans_le h.hM
  have hT := zero_lt_one.trans_le h.hT
  have hL := zero_lt_one.trans_le h.hL
  have hlog : 0 ≤ Real.log (D:ℝ) := Real.log_nonneg (by exact_mod_cast h.hDp)
  have hB : 0 ≤ B := by unfold B; positivity
  calc
    _ = ∑ x ∈ S, ∑ y ∈ S, ∑ u ∈ J, ∑ v ∈ J, Diag.term a s M c x y u v := by
      simp only [S,J,sum_product]
      refine sum_congr rfl fun l _ => sum_congr rfl fun k _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, if (x.2:ZMod p) * y.1 = (y.2:ZMod p) * x.1 then B else 0 :=
        sum_le_sum fun _ hx => sum_le_sum fun _ hy => Diag.pair h ha hs hc hx hy
    _ ≤ 48*L*T*B := by
      rw [← sum_product', ← sum_filter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (Diag.count h) hB
    _ = 460800*L*T*p*C*M*(1+Real.log D) := by unfold B; ring
    _ ≤ _ := by gcongr; norm_num
end Dwork.FKM
