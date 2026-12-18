import Conjectures.Cuts.Refutea161d96f049cc6cfb30c85c2.Part009


section
namespace GC
open gp gs GS
open DP HC PS SM Cm
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem MR (d : ℕ) : 0 < mr d := Scalar.bP (Scalar.bg d)

theorem rN (d : ℕ) : 0 < Rw d := by
  unfold Rw aC
  positivity

theorem mmp {d k J : ℕ} {θ : ℝ} (A E S D T X : Finset G)
    (Ht : S ⊆ T) (hJ : CM.NB A J)
    (Hn : ∀ x, rC (A \ E) D x <= 5)
    (cal : BC d k θ (D,E,pI A E S D,S))
    (Hx : eO (D,E,pI A E S D,S) X (degree d) θ <=
      mr d * Fintype.card G / (16 * Rw d))
    (HN : (X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ) +
      5 * (S.card : ℝ)^2 <= (Fintype.card G : ℝ)/4)
    (Hk : iB (coeff d) (degree d) θ *
      ((X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ)) <=
      mr d * Fintype.card G / 16) :
    mr d * Fintype.card G / 4 <= uM (sP k (D,E,pI A E S D,S))
      (mP (coeff d) (degree d) θ (iB (coeff d) (degree d) θ)
        (D,E,pI A E S D,S) X) := by
  classical
  let t := (D,E,pI A E S D,S)
  have HB := Scalar.ao (d := d+1) (dg d).2.1.pos
  have hba := Fp.cbT A E S T D Ht (fun x _ => Hn x) hJ
  have hm : ((X ∪ bT t).card : ℝ) <=
      (X.card : ℝ) + (T.card * 5 * (1 + D.card * J) : ℕ) := by
    exact_mod_cast (Finset.card_union_le X (bT t)).trans (Nat.add_le_add_left hba X.card)
  have hf : (ss t).card <= 5 * S.card := by
    rw [show ss t = (A \ E) ∩ (S - D) from Si ..]
    calc
      _ <= _ := CD (A \ E) S D
      _ <= ∑ _x ∈ S, 5 := Finset.sum_le_sum fun x _ => Hn x
      _ = _ := by simp [Nat.mul_comm]
  have hf' : ((fT t).card : ℝ) <= 5 * (S.card : ℝ)^2 := by
    rw [pow_two, ← mul_assoc]
    exact_mod_cast (Fp.cft t).trans (Nat.mul_le_mul_right S.card hf)
  have hid (x : G) (c : ℕ) : iM d k c θ t x =
      pM (coeff d) (degree d) θ c (sU t).card
        (k-t.2.2.1.card) (rI t x).card :=
    uI _ _ _ _ _ _ _ (Rf ..) cal.slice.nv
  apply mq (coeff d) k (degree d) _ t X HB (MR d).le
    cal.slice.nv cal.slice.theta_pos cal.slice.tl
    (by exact_mod_cast Nat.le_add_left 1 d : (1:ℝ) <= (d+1 : ℕ)) cal.parameter
  · intro x hx he
    rw [← hid]
    have hp := Fp.Ei A E S D x
      (fun h => (Finset.mem_union.mp h).elim (fun hb => hx (Finset.mem_union_right X hb)) he)
    exact le_trans (by split_ifs <;> first | exact div_nonneg (MR d).le (by norm_num) | rfl)
      (cal.EV x hp)
  · intro x hx
    rw [← hid, hx]
    exact cal.zr x
  · exact (add_le_add hm hf').trans HN
  · have he := (le_div_iff₀ (mul_pos (by norm_num) (rN d))).mp Hx
    have hb := (mul_le_mul_of_nonneg_left hm (In (coeff d) (degree d) θ)).trans Hk
    change _ + Rw d * eO t X (degree d) θ <= _
    linarith

end
end GC

end


section
section

namespace GS.Sz

open scoped BigOperators Classical

open SP PS

universe u

variable {α : Type u} [DecidableEq α]

theorem vL (T : Finset α) {θ : ℝ}
    (hθ : 0 <= θ) (hT1 : θ <= 1) :
    bV T θ (fun S => (S.card : ℝ)) <=
      (T.card : ℝ) * θ * (1 - θ) := by
  have h := Bv T hθ hT1
    (fun S => (S.card : ℝ)) (K := 1) (by
      intro t HT S _hS Ht
      rw [Finset.card_insert_of_notMem Ht, Nat.cast_add, Nat.cast_one]
      norm_num)
  simpa using h

theorem vm (T : Finset α) {θ : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) :
    bV T θ (fun S => (S.card : ℝ)) <= (T.card : ℝ) * θ := by
  calc
    _ <= (T.card : ℝ) * θ * (1 - θ) := vL T Ht hT1
    _ <= (T.card : ℝ) * θ * 1 :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (Nat.cast_nonneg _) Ht)
    _ = _ := mul_one _

theorem scu (T : Finset α) {θ a m : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (ha : 0 < a)
    (hm : (T.card : ℝ) * θ <= m) :
    bm T θ (fun S => if m + a < (S.card : ℝ) then 1 else 0) <=
      m / a ^ 2 := by
  have h := SE.Up T Ht hT1 ha
    (fun S => (S.card : ℝ)) (by simpa only [RS.MN] using hm)
  exact h.trans (div_le_div_of_nonneg_right
    ((vm T Ht hT1).trans hm) (sq_nonneg a))

theorem mQ {m : ℝ} (hm : 0 < m) :
    m / (m ^ (3 / 4 : ℝ)) ^ 2 = m ^ (-1 / 2 : ℝ) := by
  have Hq : (m ^ (3 / 4 : ℝ)) ^ 2 = m ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_mul_natCast hm.le]
    norm_num
  calc
    _ = m ^ (1 : ℝ) / m ^ (3 / 2 : ℝ) := by rw [Hq, Real.rpow_one]
    _ = m ^ (1 - 3 / 2 : ℝ) := (Real.rpow_sub hm _ _).symm
    _ = _ := by norm_num

theorem scn (T : Finset α) {θ m : ℝ}
    (Ht : 0 <= θ) (hT1 : θ <= 1) (hm : 0 < m)
    (Hn : (T.card : ℝ) * θ <= m) :
    bm T θ
      (fun S => if m + m ^ (3 / 4 : ℝ) < (S.card : ℝ) then 1 else 0) <=
        m ^ (-1 / 2 : ℝ) := by
  have h := scu T Ht hT1
    (Real.rpow_pos_of_pos hm (3 / 4 : ℝ)) Hn
  rwa [mQ hm] at h

theorem sCN
    (T : Finset α) {N : ℕ} {θ : ℝ}
    (TN : T.card <= N) (hN : 0 < N) (Ht : 0 < θ) (hT1 : θ <= 1) :
    bm T θ (fun S =>
      if (N : ℝ) * θ + ((N : ℝ) * θ) ^ (3 / 4 : ℝ) < (S.card : ℝ)
      then 1 else 0) <= ((N : ℝ) * θ) ^ (-1 / 2 : ℝ) := by
  apply scn T Ht.le hT1
    (mul_pos (Nat.cast_pos.mpr hN) Ht)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast TN) Ht.le

end GS.Sz

end

end


section
open Finset (mem_sdiff range)
section
section

namespace GS.se

open scoped BigOperators Pointwise Classical

open SP PS SE SI

open DP SM OG

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

noncomputable def fB (a : ℕ -> ℝ) (A T X : Finset G)
    (blocks : Finset (ℕ × ℕ)) (L M Q J KA nR z : ℕ)
    (θ ssM eeC KI KG ρ mmC ooC : ℝ)
    (threshold : ℕ -> ℝ) : ℝ :=
  ((T.card : ℝ) * θ * (1 - θ) *
      ((A.card : ℝ) * (2 * iB a L θ)) ^ 2) / ssM ^ 2 +
    ((nR : ℝ) * θ) ^ (-1 / 2 : ℝ) +
    ((KA : ℝ) * (T.card : ℝ) ^ 2 * θ *
      ∑ j ∈ range L, ((M - 1).choose j : ℝ)) / eeC +
    (A.card : ℝ) * ib L M Q J nR z θ KI threshold +
    (∑ b ∈ blocks,
      ((((Finset.univ \ X).card : ℝ) * (M : ℝ) ^ b.1 * KG *
        ((T.card : ℝ) * ρ) ^ b.2) / mmC +
        Ob A.card (Finset.univ \ X).card T.card
          b.1 b.2 M J θ KG ρ / ooC))

theorem eg
    (a : ℕ -> ℝ) (A E0 T D X : Finset G) (blocks : Finset (ℕ × ℕ))
    (L M Q J KA nR z : ℕ)
    {θ ssE ssM eeC KI KG ρ mmC ooC : ℝ}
    (threshold : ℕ -> ℝ)
    (Ht : 0 < θ) (hT1 : θ <= 1) (hma : 0 < ssM) (hext : 0 < eeC)
    (Hk : 0 <= KI) (Gu : 0 <= KG) (hρ : 0 <= ρ)
    (hhC : 0 < mmC) (Hv : 0 < ooC)
    (hSC : ∀ r : ℕ, Th.Mp a L θ r <=
      (if r = 0 then 1 else 0) + ssE)
    (hE0 : E0 ⊆ A) (hT : T.card <= nR) (hO : 0 < nR)
    (hM : ∀ x : G, x ∉ X -> rC A T x <= M)
    (hQ : ∀ v : G, v ∉ D -> (T.filter (fun s => s - v ∈ A)).card <= Q)
    (hJ : CM.NB A J)
    (hhA : ∀ q ∈ T, rC (A \ E0) D q <= KA)
    (ht : ∀ j ∈ range L, 0 < threshold (j + 1)) (hz : 1 <= z)
    (hsm : fB a A T X blocks L M Q J KA nR z
      θ ssM eeC KI KG ρ mmC ooC threshold < 1) :
    ∃ S ⊆ T,
      fS a L θ A S <=
        (Hs A T).card + ssE * (Fintype.card G : ℝ) + ssM /\
      fS a L θ (A \ E0) S <=
        (Hs A T).card + ssE * (Fintype.card G : ℝ) + ssM +
          (E0.card : ℝ) * (S.card : ℝ) * (2 * iB a L θ) /\
      (S.card : ℝ) <= (nR : ℝ) * θ + ((nR : ℝ) * θ) ^ (3 / 4 : ℝ) /\
      (∑ x ∈ eT (D, E0, pI A E0 S D, S) \ X,
        if sC (D, E0, pI A E0 S D, S) x <= L then
          (θ⁻¹) ^ sC (D, E0, pI A E0 S D, S) x else 0)
          <= eeC /\
      (∀ u ∈ A \ pI A E0 S D,
        MD.ri L θ KI (A \ E0) S X u <=
          ∑ j ∈ range L, threshold (j + 1)) /\
      (∀ b ∈ blocks,
        mM A T (Finset.univ \ X) b.1 b.2 θ KG ρ S <= mmC /\
        oM A T (Finset.univ \ X) b.1 b.2 θ KG ρ S <= ooC) := by
  classical
  let ssC := (Hs A T).card + ssE * (Fintype.card G : ℝ) + ssM
  let SSc := (nR : ℝ) * θ + ((nR : ℝ) * θ) ^ (3 / 4 : ℝ)
  let ia := ∑ j ∈ range L, threshold (j + 1)
  let cha := tO (A \ E0) T D X L θ
  let bd : ℕ -> Finset G -> Prop := fun i S => match i with
    | 0 => ssC < fS a L θ A S
    | 1 => SSc < (S.card : ℝ)
    | 2 => eeC < cha S
    | 3 => ∃ u ∈ A \ E0, u ∉ pI A E0 S D /\
        ia < MD.ri L θ KI A S X u
    | _ => gF A T (Finset.univ \ X) blocks θ KG ρ mmC ooC S
  have Hsc := fSu a L Ht hT1 hma hSC A T
  have hsi := Sz.sCN T hT hO Ht hT1
  have Hn : ∀ x : G, x ∉ X -> rC (A \ E0) T x <= M := by
    intro x hx
    exact (Rm Finset.sdiff_subset (Finset.Subset.refl T) x).trans
      (hM x hx)
  have Hr : bm T θ (fun S => if eeC < cha S then 1 else 0) <=
      ((KA : ℝ) * (T.card : ℝ) ^ 2 * θ *
        ∑ j ∈ range L, ((M - 1).choose j : ℝ)) / eeC := by
    apply (le_div_iff₀ hext).mpr
    have hm := RS.Sm T Ht.le hT1 cha eeC
      (fun S _ => tN _ _ _ _ _ Ht.le S)
    simpa only [mul_comm] using hm.trans
      (Ou (A \ E0) T D X L KA M Ht hhA Hn)
  have hIN := AR threshold hT hM hQ hJ
    Ht hT1 Hk ht hz (E0 := E0)
  have hfg := gl A T (Finset.univ \ X) blocks M J
    (fun x hx => hM x (mem_sdiff.mp hx).2) hJ Ht hT1 Gu hρ hhC Hv
  have hsum : (∑ i ∈ range 5,
      bm T θ (fun S => if bd i S then 1 else 0)) <=
      fB a A T X blocks L M Q J KA nR z
        θ ssM eeC KI KG ρ mmC ooC threshold := by
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      bd, ssC, SSc, cha, ia, fB] using
      (add_le_add) (add_le_add (add_le_add (add_le_add Hsc hsi) Hr) hIN) hfg
  obtain ⟨S, hST, hgo⟩ := RS.ess
    T Ht.le hT1 (range 5) (fun i S => ¬ bd i S)
    (by
      refine lt_of_le_of_lt (le_trans ?_ hsum) hsm
      apply Finset.sum_le_sum
      intro i _
      apply Bm T Ht.le hT1
      intro S _
      by_cases h : bd i S <;> simp [h])
  have hhs : fS a L θ A S <= ssC := by
    exact le_of_not_gt (hgo 0 (by simp))
  have HN : fS a L θ (A \ E0) S <= ssC +
      (E0.card : ℝ) * (S.card : ℝ) * (2 * iB a L θ) := by
    have hd := (le_abs_self (fS a L θ (A \ E0) S - fS a L θ A S)).trans
      (aF a L θ A E0 S hE0)
    linarith
  have Hhs : (S.card : ℝ) <= SSc := le_of_not_gt (hgo 1 (by simp))
  have HR : cha S <= eeC := le_of_not_gt (hgo 2 (by simp))
  have hHS : ¬ ∃ u ∈ A \ E0, u ∉ pI A E0 S D /\
      ia < MD.ri L θ KI A S X u :=
    hgo 3 (by simp)
  have hhS : ¬ gF A T (Finset.univ \ X) blocks θ KG ρ mmC ooC S :=
    hgo 4 (by simp)
  refine ⟨S, hST, hhs, HN, Hhs,
    (aO A E0 T S D X hST L Ht.le).trans
      HR, ?_, ?_⟩
  · intro u hu
    obtain ⟨HU, Hu⟩ := mem_sdiff.mp hu
    have he0 : u ∉ E0 := fun h => Hu (Finset.mem_union_left _ h)
    have hhI : MD.ri L θ KI A S X u <= ia := by
      apply le_of_not_gt
      intro HB
      exact hHS ⟨u, mem_sdiff.mpr ⟨HU, he0⟩, Hu, HB⟩
    exact (rII A (A \ E0) S X u L
      Ht.le Hk Finset.sdiff_subset).trans hhI
  · intro b hb
    constructor
    · apply le_of_not_gt
      intro HB
      exact hhS ⟨b, hb, Or.inl HB⟩
    · apply le_of_not_gt
      intro HB
      exact hhS ⟨b, hb, Or.inr HB⟩

end GS.se

end

end

end

section
namespace GC
open gp gs GS SM se
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

def eC (d p : ℕ) := mr d * p / (16*Rw d)
def FA (d k p : ℕ) (A T X : Finset G) : ℝ :=
  let L := degree d
  let θ := theta L k
  fB (coeff d) A T X (pB L) L (M L k) (oC k) (cC k) 5
    (d*k) (moment L) θ (mr d*p/256) (eC d p) 2 (aM L) (2/k)
    (mB L (Pm d L) p k) (oB L (oc d L) k)
    (fun _ => rt d L k)

end
end GC

end


section
namespace GC
open Filter Topology gp gs GS
open PS SM Cm se OG
noncomputable section
universe u

theorem Ea (d : ℕ) (hd : 0 < d) :
    ∀ᶠ k : ℕ in atTop, ∀ (G : Type u) [AddCommGroup G] [DecidableEq G] [Fintype G],
      k^2 <= Fintype.card G -> Fintype.card G <= 4*k^2 ->
      ∀ A T X : Finset G, A.card = k -> T.card <= d*k -> FA d k (Fintype.card G) A T X < 1 := by
  let L := degree d
  have hL : 2 <= L := (dg d).1
  have hβ := MR d
  have hR := rN d
  have hhM := (TO hL).inv_tendsto_atTop.const_mul (2* (pB L).card : ℝ)
  rw [mul_zero] at hhM
  filter_upwards [Vs d hL hβ,ees d hL hβ hR,sss hd hL,
    EI d hL,ga hL,hhM.eventually_le_const (by norm_num : (0:ℝ)<1/10),
    eventually_ge_atTop 1] with k hv he hs hi hg HK hk
  intro G _ _ _ hp H4 A T X hA hT
  let p := Fintype.card G
  let θ := theta L k
  let m := M L k
  have Hk : (1:ℝ) <= k := by exact_mod_cast hk
  have hp' : (k:ℝ)^2 <= p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := (sq_pos_of_pos (zero_lt_one.trans_le Hk)).trans_le hp'
  have Ht : 0 < θ := Real.rpow_pos_of_pos (zero_lt_one.trans_le Hk) _
  have hT1 : θ <= 1 := Real.rpow_le_one_of_one_le_of_nonpos Hk (neg_nonpos.mpr (gT hL).sT.le)
  have hm : 0 < (m:ℝ) := zero_lt_one.trans_le (Mo hL hk)
  have hT' : (T.card:ℝ) <= d*(k:ℝ) := by exact_mod_cast hT
  have hB := il (coeff d) L Ht hT1 zero_le_one
    (fun i _ => Scalar.ao (d:=d+1) (dg d).2.1.pos i)
  rw [one_mul] at hB
  have hB0 := In (coeff d) L θ
  have Hv : ((T.card:ℝ)*θ*(1-θ)*((k:ℝ)*(2*iB (coeff d) L θ))^2) /
      (mr d*p/256)^2 <= 1/10 := by
    apply (div_le_iff₀ (by positivity : 0 < (mr d*p/256)^2)).2
    calc
      _ <= (d*(k:ℝ)*θ*1)*((k:ℝ)*(2*SL L k))^2 := by
        have hh : 0 <= 1-θ := by linarith
        gcongr
        all_goals first | linarith | exact hB
      _ <= (1/10)*(mr d*(k:ℝ)^2/256)^2 := by simpa only [mul_one] using hv
      _ <= _ := by gcongr
  have he' : (5:ℝ)*(T.card:ℝ)^2*θ*(∑ j ∈ Finset.range L, ((m-1).choose j : ℝ)) /
      eC d p <= 1/10 := by
    apply (div_le_iff₀ (show 0 < eC d p by unfold eC; positivity)).2
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hT' 2) (by norm_num)) Ht.le)
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)).trans (he.trans (by unfold eC; gcongr))
  let Z := (Finset.univ : Finset G) \ X
  have hz : Z.card <= p := Finset.card_le_univ _
  let μ := mB L (Pm d L) p k
  let Δ := oB L (oc d L) k
  have Hu := pe d L
  have hΔ := OP d L
  have hmp : 0 < μ := by unfold μ mB; positivity
  have hdp : 0 < Δ := by unfold Δ oB; positivity
  have hb (b : ℕ × ℕ) (hb : b ∈ pB L) := bk d L k p k Z.card T.card
    (cC k) b.1 b.2 θ hk le_rfl hz H4 hT (Mo hL hk) ((mb L b).mp hb).2.2.2 Ht hT1 hg
  have HB : (∑ b ∈ pB L,
      ((Z.card:ℝ)*(m:ℝ)^b.1*aM L*((T.card:ℝ)*(2/k))^b.2 / μ +
      Ob k Z.card T.card b.1 b.2 m (cC k) θ (aM L) (2/k) / Δ)) <= 1/10 := by
    calc
      _ <= ∑ _b ∈ pB L, ((m:ℝ)⁻¹ + (m:ℝ)⁻¹) := by
        apply Finset.sum_le_sum
        intro b hme
        apply add_le_add
        · apply (div_le_iff₀ hmp).2
          refine (hb b hme).1.trans_eq ?_
          change _ = (m:ℝ)⁻¹*(Pm d L*p*(m:ℝ)^(L+1))
          rw [pow_succ]; field_simp
          rfl
        · apply (div_le_iff₀ hdp).2
          refine (hb b hme).2.trans_eq ?_
          change _ = (m:ℝ)⁻¹*(oc d L*(k:ℝ)^3*(m:ℝ)^(2*L+1))
          rw [pow_succ]; field_simp
          exact (pow_succ (m:ℝ) (2*L)).symm
      _ = 2*((pB L).card:ℝ)*(m:ℝ)⁻¹ := by simp; ring
      _ <= _ := HK
  unfold FA fB
  rw [hA]
  exact (add_le_add (add_le_add (add_le_add (add_le_add Hv hs) he') hi) HB).trans_lt (by norm_num)

end
end GC

end


section
namespace GC
open gp gs GS
open PS DP SM Cm HC
open DA So se Filter
open scoped Pointwise
noncomputable section
variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

theorem ssp {d k J : ℕ} (hd : 0 < d) (hk : 1 <= k)
    (hp : k^2 <= Fintype.card G) (hJ : J <= cC k)
    (A T X : Finset G) (hgate : Cg A J (cN k))
    (hT : T.card <= d*k) (hX : X.card <= mA (degree d) k)
    (hpr : ∀ x : G, x ∉ X -> (rC A T x : ℝ) <= pr (degree d) k)
    (hho : ((Hs A T).card : ℝ) < mr d/128 * Fintype.card G)
    (hD : (ME.Hc A T ((k:ℝ)^(3/4:ℝ))).card <= cN k)
    (hs : DB d (degree d) k (mr d))
    (HR : ∀ t : SD G,
      SC (es (degree d)) (2*d) k t ->
      (t.2.2.2.card : ℝ) <= bU d (es (degree d)) k ->
      pb k t /\ BC d k (theta (degree d) k) t)
    (hSC : ∀ r : ℕ, Th.Mp (coeff d) (degree d) (theta (degree d) k) r <=
      (if r=0 then 1 else 0) + mr d/256)
    (hsm : FA d k (Fintype.card G) A T X < 1) :
    ∃ D E S : Finset G, S ⊆ T /\ gs.Sa d (degree d) k (coeff d) (mr d)
      (mC d (degree d)) (oc d (degree d)) A X D E S := by
  classical
  let p := Fintype.card G
  let L := degree d
  let θ := theta L k
  let D := ME.Hc A T ((k:ℝ)^(3/4:ℝ))
  have hL : 2 <= L := (dg d).1
  have Hk : (1:ℝ) <= k := by exact_mod_cast hk
  have hp' : (k:ℝ)^2 <= p := by exact_mod_cast hp
  have pp : (0:ℝ) < p := lt_of_lt_of_le (by positivity : 0 < (k:ℝ)^2) hp'
  have Ht : 0 < θ := Real.rpow_pos_of_pos (zero_lt_one.trans_le Hk) _
  have hT1 : θ <= 1 := Real.rpow_le_one_of_one_le_of_nonpos Hk (neg_nonpos.mpr (gT hL).sT.le)
  have hm := zero_lt_one.trans_le (Mo hL hk)
  have hβ := MR d
  have hR := rN d
  have HB := Scalar.ao (d:=d+1) (dg d).2.1.pos
  have hco : CM.NB A (cC k) := fun x hx => (hgate.1 x hx).trans hJ
  obtain ⟨E,hEA,hE,H6⟩ := hgate.2 D hD
  have Hn (x : G) : rC (A \ E) D x <= 5 := by have := H6 x; omega
  have hPR (x : G) (hx : x ∉ X) : rC A T x <= M L k := by
    exact_mod_cast (hpr x hx).trans (Mb hL hk).1
  have hQ (v : G) (hv : v ∉ D) : (T.filter (fun t => t-v ∈ A)).card <= oC k :=
    Nat.le_floor (ME.Oc hv)
  have hμ := pe d L
  have hΔ := OP d L
  have Hu : 0 < mB L (Pm d L) p k := by unfold mB; positivity
  have hhc : 0 < oB L (oc d L) k := by unfold oB; positivity
  have HT : 0 < rt d L k := by unfold rt ro; positivity
  obtain ⟨S,hST,_,Hsc,hsi,Hx,HN,Hr⟩ := eg
    (coeff d) A E T D X (pB L) L (M L k) (oC k) (cC k) 5 (d*k) (moment L)
    (fun _ => rt d L k) Ht hT1
    (by positivity : 0 < mr d * p/256)
    (by unfold eC; positivity : 0 < eC d p)
    (by norm_num : (0:ℝ) <= 2) (by positivity : 0 <= aM L) (by positivity : (0:ℝ) <= 2/k)
    Hu hhc hSC hEA hT (Nat.mul_pos hd hk) hPR hQ hco (fun x _ => Hn x)
    (fun _ _ => HT) (Nat.le_add_left 1 _) hsm
  let t := (D,E,pI A E S D,S)
  have hS : (S.card:ℝ) <= d * gs.Ss L k + (d * gs.Ss L k)^(3/4:ℝ) := by
    simpa only [gs.Se hk, Nat.cast_mul,mul_assoc] using hsi
  have hs1 : 1 <= (d:ℝ) * gs.Ss L k := one_le_mul_of_one_le_of_one_le
    (by exact_mod_cast hd) (Real.one_le_rpow Hk (by linarith [(gT hL).Eo,(gT hL).rH]))
  have hc : (S.card:ℝ) <= 2*d*gs.Ss L k := by
    have hu := Real.rpow_le_rpow_of_exponent_le hs1 (by norm_num : (3/4:ℝ) <= 1)
    rw [Real.rpow_one] at hu
    linarith
  have hSc : S.card <= cP d L k := Nat.le_floor hc
  have hca : SC (es L) (2*d) k t :=
    SC.oa hD hE (Ci A E S D 5 (fun x _ => Hn x))
      (by change (S.card:ℝ) <= 2*d*(k*theta L k); rwa [← gs.Se hk])
  obtain ⟨sizes,cal⟩ := HR t hca (by
    change (S.card:ℝ) <= d*(k*theta L k) + (d*(k*theta L k))^(3/4:ℝ)
    rwa [← gs.Se hk])
  have hCO (c j : ℕ) (Hj : c+j <= L) : |Sc (coeff d) θ c j| <= aM L/θ^(c+j) := by
    simpa only [one_mul,div_eq_mul_inv,inv_pow] using
      aa (coeff d) L Ht hT1 zero_le_one (fun i _ => HB i) c j Hj
  have hF : ss t ⊆ A := by
    rw [show ss t = (A \ E) ∩ (S - D) from Si ..]
    exact Finset.inter_subset_left.trans Finset.sdiff_subset
  have hO := SA.Og (coeff d) A T X k L t
    hF hST sizes.RF Ht.le (by positivity : 0 <= aM L) Hu.le
    sizes.density_le hCO Hr
  have hba : (T.card*5*(1+D.card*cC k)) <= bC d k :=
    Nat.mul_le_mul (Nat.mul_le_mul_right 5 hT) (Nat.add_le_add_left (Nat.mul_le_mul_right _ hD) 1)
  have HK : (X.card:ℝ)+(T.card*5*(1+D.card*cC k):ℕ) <=
      (mA L k:ℝ)+(bC d k:ℝ) := by exact_mod_cast Nat.add_le_add hX hba
  have hhS : (S.card:ℝ) <= cP d L k := by exact_mod_cast hSc
  let B := iB (coeff d) L θ
  have hB : B <= SL L k := by
    change iB (coeff d) L θ <= 2^L*(θ⁻¹)^L
    simpa only [one_mul] using il (coeff d) L Ht hT1 zero_le_one (fun i _ => HB i)
  have hB0 : 0 <= B := In ..
  refine ⟨D,E,S,hST,hD,hEA,hE,Hn,hSc,hS,?_,?_,?_⟩
  · apply mmp A E S D T X hST hco Hn cal Hx
    · exact (add_le_add HK (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hhS 2)
        (by norm_num))).trans (hs.exc.trans (by gcongr))
    · exact (mul_le_mul hB HK (by positivity) (hB0.trans hB)).trans (hs.mas.trans (by gcongr))
  · convert hO using 1
    unfold mB mC blocks
    ring
  · intro Y hY hb
    have Hy : Y ⊆ A \ E := by
      intro u hu
      obtain ⟨HU,huP⟩ := Finset.mem_sdiff.mp (hY hu)
      exact Finset.mem_sdiff.mpr ⟨HU,fun he => huP (Finset.mem_union_left _ he)⟩
    have hDE := MD.fSd (coeff d) L
      (by omega) Ht hT1 zero_le_one (show 0 <= (L:ℝ)*rt d L k by positivity)
      (fun i _ => HB i) (A \ E) Y S X (Bd L k) Hy hb (fun u hu => by simpa using HN u (hY hu))
    have hE' : (E.card:ℝ) <= (30*cN k:ℕ) := by exact_mod_cast hE
    have heS : (E.card:ℝ)*S.card*(2*B) <= (30*cN k:ℕ)*(cP d L k:ℝ)*(2*SL L k) := by gcongr
    have heX : 2*B*(X.card:ℝ) <= 2*SL L k*(mA L k:ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hB (by norm_num)) (by exact_mod_cast hX)
        (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (hB0.trans hB))
    have hhB := mul_le_mul_of_nonneg_left hp' hβ.le
    linarith only [hDE,Hsc,hho,heS,heX,hs.score,hhB]

end
end GC

end


section
namespace GC
open Filter Topology gp gs GS
open PS HC So
noncomputable section

theorem ey : ∀ᶠ p : ℕ in atTop, Pr.J p <= cC (Nat.sqrt p) := by
  have h := GS.Asymptotics.JZ (a:=-(1/16)) (by norm_num)
  filter_upwards [h.eventually_le_const zero_lt_one,GS.Asymptotics.nT.eventually_ge_atTop 1]
    with p hp hk
  have Hk : (0:ℝ) < Nat.sqrt p := by exact_mod_cast hk
  rw [Real.rpow_neg Hk.le,← div_eq_mul_inv] at hp
  exact Nat.le_floor ((show (Pr.J p:ℝ) <= (Pr.J p:ℝ)+1 by linarith).trans
    ((div_le_one (Real.rpow_pos_of_pos Hk _)).mp hp))

theorem sso (d : ℕ) (hd : 0 < d) :
    OB d (coeff d) (mr d)
      (mC d (degree d)) (oc d (degree d)) := by
  let _ : Inhabited RB := ⟨⟨d,hd⟩⟩
  let L := degree d
  have hL := (dg d).2.1
  have hβ := MR d
  have ht : Tendsto (theta L) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (bG d).sT).comp tendsto_natCast_atTop_atTop
  have hSC := Th.EM (coeff d) L (Scalar.Nz hL.pos)
    (Scalar.nN hL) (fun r hr => by
      change ∑ j ∈ Finset.range (Scalar.bD d + 1),
        Scalar.nC (Scalar.bD d) (d+1) j * (r.choose j : ℝ) <= 0
      simpa only [if_neg (Nat.ne_of_gt hr)] using Scalar.BW d r)
    (show 0 < mr d / 256 by positivity)
  have Hk := GS.Asymptotics.ps
  have hps := GS.Asymptotics.pv
  filter_upwards [Hk.eventually (ED d (dg d).1 hβ),
    Hk.eventually (Ea.{0} d hd),Hk.eventually (ht.eventually hSC),
    EA d,hps.eventually ey,
    hps.eventually Hg.eh] with p Ht hfa hsc HR hJ hHC
  intro A hA hgate T hT X hX hpr hho
  let k := Nat.sqrt (p:ℕ)
  have hk : 1 <= k := hHC.1
  have hpp : k^2 <= Fintype.card (ZMod (p:ℕ)) := by rw [ZMod.card]; exact Nat.sqrt_le' _
  have H4 : Fintype.card (ZMod (p:ℕ)) <= 4*k^2 := by
    rw [ZMod.card]
    exact (Nat.lt_succ_sqrt' _).le.trans (by nlinarith [Nat.mul_le_mul_left k hk])
  have hsm := hfa (ZMod (p:ℕ)) hpp H4 A T X hA hT
  have hD := Hg.Hh hk hA hT hgate.1 hHC.2
  obtain ⟨D,E,S,_,Hr⟩ := ssp hd hk hpp hJ A T X hgate hT hX hpr hho hD Ht HR
    (hsc (Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hk) (neg_nonpos.mpr (bG d).sT.le))) hsm
  exact ⟨D,E,S,Hr⟩

theorem Fx (d : ℕ) (hd : 0 < d) :
    ∃ Cμ Cδ : ℝ, 0 <= Cμ /\ 0 < Cδ /\ OB d
      (Scalar.nC (degree d) (d+1)) (Scalar.BD (degree d) (d+1)) Cμ Cδ :=
  ⟨mC d (degree d),oc d (degree d),
    mul_nonneg (Nat.cast_nonneg _) (pe ..).le,OP ..,sso d hd⟩

end
end GC

end



theorem OMA.disproof : ¬ (Green39.VariantTheta) :=
  GI.dR GC.Fx

