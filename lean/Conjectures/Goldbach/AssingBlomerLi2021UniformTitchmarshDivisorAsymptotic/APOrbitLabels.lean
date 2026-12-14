import Conjectures.Goldbach.AssingBlomerLi2021UniformTitchmarshDivisorAsymptotic.APOrbitRow

/-! The two short modulus labels and their change of variables. -/

noncomputable section
open Dwork.Tau.Mean.Geom Finset
open scoped Classical

namespace TDAP.Complete


open Goldbach.Dyadic2k.HighModulus
open scoped SchwartzMap FourierTransform
open scoped ContDiff Topology

open Fold Filter

variable {x M N Q c n m g e f d s : ℕ} {a Δ : ℤ}


namespace Frame


def pairs (Q c b n m g e f : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc Q (2*Q)) ×ˢ (Icc Q (2*Q))).filter fun z =>
    z.1.gcd z.2 = g ∧ n.Coprime z.1 ∧ m.Coprime z.2 ∧
    z.1 ≡ b [MOD c] ∧ z.2 ≡ b [MOD c] ∧ e ∣ z.1/g ∧ f ∣ z.2/g

def pack (g e s : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (s*(w.2/g),w.1/g/e)
def unpack (g e s : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (g*(e*w.2),g*(w.1/s))

def tag (c d f : ℕ) (w : ℕ × ℕ) : ℕ × ℕ := (w.2 % J c d,w.1 % (f*J c d))

def labels (c d b g e f s : ℕ) : Finset (ℕ × ℕ) :=
  ((range (J c d)) ×ˢ (range (f*J c d))).filter fun l =>
    l.1.Coprime d ∧ g*(e*l.1) ≡ b [MOD c] ∧ f ∣ l.2 ∧ g*l.2 ≡ s*b [MOD c]

def tile (Q c d m g e f s : ℕ) (l : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  ((strip Q s c d m g e f l.2) ×ˢ (Icc 1 ⌊4*U Q g e⌋₊)).filter fun w =>
    (w.2:ZMod (J c d)) = l.1 ∧ w.2.Coprime w.1

def active (Q g e s : ℕ) (w : ℕ × ℕ) : Prop :=
  unpack g e s w ∈ (Icc Q (2*Q)) ×ˢ (Icc Q (2*Q))

variable {b : ℕ} {w l : ℕ × ℕ}

theorem pair_data (h : w ∈ pairs Q c b n m g e f) :
    g*(e*(w.1/g/e)) = w.1 ∧ g*(w.2/g) = w.2 ∧ f ∣ w.2/g ∧
    n.Coprime w.1 ∧ m.Coprime w.2 ∧ w.1 ≡ b [MOD c] ∧ w.2 ≡ b [MOD c] := by
  obtain ⟨_,hg,hn,hm,h₁,h₂,he,hf⟩ := mem_filter.mp h
  exact ⟨by rw [Nat.mul_div_cancel' he,← hg,Nat.mul_div_cancel' (Nat.gcd_dvd_left w.1 w.2)],
    by rw [← hg,Nat.mul_div_cancel' (Nat.gcd_dvd_right w.1 w.2)],hf,hn,hm,h₁,h₂⟩

variable (p : Frame x M N Q c a n m g e f d s Δ)
include p


theorem unpack_pack (h : w ∈ pairs Q c b n m g e f) : unpack g e s (pack g e s w) = w := by
  exact Prod.ext (pair_data h).1 (by
    simp only [pack,unpack,Nat.mul_div_cancel_left _ p.pos.2.2.2,(pair_data h).2.1])

theorem pack_unpack (h : w ∈ tile Q c d m g e f s l) : pack g e s (unpack g e s w) = w := by
  have hs := (mem_strip.mp (mem_product.mp (mem_filter.mp h).1).1).2.1
  simp only [pack,unpack,Nat.mul_div_cancel_left _ p.glo,Nat.mul_div_cancel_left _ p.elo,
    Nat.mul_div_cancel' hs,Prod.mk.eta]

theorem label_mem (h : w ∈ pairs Q c b n m g e f) :
    tag c d f (pack g e s w) ∈ labels c d b g e f s := by
  obtain ⟨hq,hw,hf,hn,_,hu,hv⟩ := pair_data h
  have hd : (w.1/g/e).Coprime d := by
    exact (hn.symm.of_dvd_left ((Nat.div_dvd_of_dvd (mem_filter.mp h).2.2.2.2.2.2.1).trans
      (Nat.div_dvd_of_dvd (by rw [← (mem_filter.mp h).2.1]; exact Nat.gcd_dvd_left _ _)))).of_dvd_right
      (by rw [p.split]; exact dvd_mul_right _ _)
  let i := Nat.mod_modEq (w.1/g/e) (J c d)
  let j := Nat.mod_modEq (s*(w.2/g)) (f*J c d)
  have hi := (i.of_dvd (dvd_mul_right c d)).mul_left e |>.mul_left g
  have hj := (j.of_dvd (dvd_mul_of_dvd_right (dvd_mul_right c d) f)).mul_left g
  rw [hq] at hi
  rw [mul_left_comm g s,hw] at hj
  exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ p.jpos),
    mem_range.mpr (Nat.mod_lt _ (mul_pos p.flo p.jpos))⟩,
    (show (w.1/g/e % J c d).Coprime d by
      rw [Nat.coprime_iff_gcd_eq_one,(i.of_dvd (dvd_mul_left d c)).gcd_eq]
      exact hd),hi.trans hu,(j.dvd_iff (dvd_mul_right _ _)).mpr (dvd_mul_of_dvd_right hf s),
    hj.trans (hv.mul_left s)⟩

theorem small_box {z y : ℕ} (hq : g*(e*z) ∈ Icc Q (2*Q)) (hw : g*y ∈ Icc Q (2*Q)) :
    z ∈ Icc 1 ⌊4*U Q g e⌋₊ ∧ s*y ∈ Icc 1 ⌊3*C s Q g⌋₊ := by
  have hp : (0:ℝ) < Q := by exact_mod_cast p.qpos
  have hh {q : ℕ} (h : q ∈ Icc Q (2*Q)) : (q:ℝ)/Q ≤ 2 :=
    (div_le_iff₀ hp).mpr (by exact_mod_cast (mem_Icc.mp h).2)
  have ez : 0 < z := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero,mul_zero] at hq
    exact p.qpos.not_ge (mem_Icc.mp hq).1)
  have ey : 0 < y := Nat.pos_of_ne_zero (fun h => by
    rw [h,mul_zero] at hw
    exact p.qpos.not_ge (mem_Icc.mp hw).1)
  refine ⟨mem_Icc.mpr ⟨ez,Nat.le_floor ((div_le_iff₀ p.upos).mp ?_)⟩,
    mem_Icc.mpr ⟨Nat.mul_pos p.pos.2.2.2 ey,Nat.le_floor ((div_le_iff₀ p.cpos).mp ?_)⟩⟩
  · rw [p.u_eq]
    exact (hh hq).trans (by norm_num)
  · rw [p.v_eq]
    exact (hh hw).trans (by norm_num)

theorem into_tile (hb : b.Coprime c) (hnc : n.Coprime c)
    (hdm : ∀ y, m.Coprime y → d.Coprime y)
    (h : w ∈ pairs Q c b n m g e f) :
    pack g e s w ∈ tile Q c d m g e f s (tag c d f (pack g e s w)) := by
  obtain ⟨hq,hw,_,hn,hm,_,hv⟩ := pair_data h
  have hv' : c.Coprime w.2 := by
    rw [Nat.coprime_comm,Nat.coprime_iff_gcd_eq_one,hv.gcd_eq]
    exact hb
  have gd := (mem_filter.mp h).2.1
  have hg : (w.1/g).Coprime (w.2/g) := by
    rw [← gd]
    exact Nat.coprime_div_gcd_div_gcd (gd.symm ▸ p.glo)
  have he := (mem_filter.mp h).2.2.2.2.2.2.1
  have hy := Nat.div_dvd_of_dvd (show g ∣ w.2 by rw [← gd]; exact Nat.gcd_dvd_right _ _)
  have hz := (Nat.div_dvd_of_dvd he).trans
    (Nat.div_dvd_of_dvd (show g ∣ w.1 by rw [← gd]; exact Nat.gcd_dvd_left _ _))
  have hs : s ∣ n := by rw [p.split]; exact dvd_mul_left _ _
  have hcs := (hnc.of_dvd_left hs).symm
  have hds := p.pure.symm
  have hes : e.Coprime s := ((hn.symm.of_dvd_left
    (he.trans (Nat.div_dvd_of_dvd (by rw [← gd]; exact Nat.gcd_dvd_left _ _)))).of_dvd_right hs)
  have hdy := (hdm _ hm).of_dvd_right hy
  have hct := hcs.mul_right (hv'.of_dvd_right hy)
  have hdt := hds.mul_right hdy
  have hmt := p.disj.symm.mul_right (hm.of_dvd_right hy)
  have het := hes.mul_right (hg.of_dvd_left he)
  have hsx := p.small_box (z:=w.1/g/e) (y:=w.2/g)
    (hq.symm ▸ (mem_product.mp (mem_filter.mp h).1).1)
    (hw.symm ▸ (mem_product.mp (mem_filter.mp h).1).2)
  refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_strip.mpr ⟨hsx.2,dvd_mul_right _ _,
    (hct.mul_left hdt).mul_left (hdt.mul_left (hmt.mul_left het)),?_⟩,hsx.1⟩,?_,
    ((hn.symm.of_dvd_left hz).of_dvd_right hs).mul_right (hg.of_dvd_left (Nat.div_dvd_of_dvd he))⟩
  all_goals exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq _ _).symm

omit p in
theorem tag_eq (hl : l ∈ labels c d b g e f s) (h : w ∈ tile Q c d m g e f s l) :
    tag c d f w = l := by
  obtain ⟨hi,hj⟩ := mem_product.mp (mem_filter.mp hl).1
  obtain ⟨ht,hz,_⟩ := mem_filter.mp h
  have he := (mem_strip.mp (mem_product.mp ht).1).2.2.2
  exact Prod.ext (Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp hz)
      (Nat.mod_eq_of_lt (mem_range.mp hi)))
    (Eq.trans ((ZMod.natCast_eq_natCast_iff _ _ _).mp he) (Nat.mod_eq_of_lt (mem_range.mp hj)))

theorem from_tile (hn : n.Coprime g) (hm : m.Coprime g) (he : n.Coprime e)
    (hnc : n.Coprime c) (hsf : s.Coprime f)
    (hl : l ∈ labels c d b g e f s) (h : w ∈ tile Q c d m g e f s l)
    (hw : active Q g e s w) : unpack g e s w ∈ pairs Q c b n m g e f := by
  obtain ⟨_,hi,hz,hf,hj⟩ := mem_filter.mp hl
  obtain ⟨ht,hur⟩ := mem_filter.mp h
  have htx := (mem_product.mp ht).1
  obtain ⟨_,hs,_,hmm⟩ := mem_strip.mp htx
  obtain ⟨_,hni,hmj,hg,_⟩ := p.members hn hm he hi htx hur
  have hz' := ((ZMod.natCast_eq_natCast_iff _ _ _).mp hur.1).of_dvd (dvd_mul_right c d)
  have hx' := (strip_class htx).of_dvd (dvd_mul_right c d)
  have hsc := hnc.of_dvd_left (show s ∣ n by rw [p.split]; exact dvd_mul_left _ _)
  have hxc : g*(w.1/s) ≡ b [MOD c] := by
    apply Nat.ModEq.cancel_left_of_coprime hsc.symm.gcd_eq_one
    rw [mul_left_comm s g,Nat.mul_div_cancel' hs]
    exact (hx'.mul_left g).trans hj
  have hf' := (((ZMod.natCast_eq_natCast_iff _ _ _).mp hmm).dvd_iff
    (dvd_mul_right f (J c d))).mpr hf
  refine mem_filter.mpr ⟨hw,?_,hni,hmj,((hz'.mul_left e).mul_left g).trans hz,hxc,?_,?_⟩
  · simp only [unpack,Nat.gcd_mul_left,hg.gcd_eq_one,mul_one]
  · simp only [unpack,Nat.mul_div_cancel_left _ p.glo]
    exact dvd_mul_right _ _
  · simp only [unpack,Nat.mul_div_cancel_left _ p.glo]
    exact hsf.symm.dvd_of_dvd_mul_left (by rw [Nat.mul_div_cancel' hs];exact hf')

end Frame

end TDAP.Complete
end
