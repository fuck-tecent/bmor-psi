import Mathlib
import Conjectures.PrimeCertificateComplexity.EvenOrderDensity
import Conjectures.PrimeCertificateComplexity.ReducedEcppNode.ManinTwist

private theorem groupCount (G : Type) [AddCommGroup G] [Fintype G] (q k : ℕ)
    (hq : q.Prime) (hnd : ¬ q ∣ k) (hG : Fintype.card G = k*q) : (by
  classical
  exact (∀ x : G, q • (k • x) = 0) ∧
    q * ((Finset.univ : Finset G).filter (fun x => k • x ≠ 0)).card = (q-1)*Fintype.card G) := by
  classical
  have hkill (x : G) : q • (k • x) = 0 := by
    rw [smul_smul, mul_comm q k, ← hG, card_nsmul_eq_zero]
  refine ⟨hkill, ?_⟩
  let f : G →+ G := k • AddMonoidHom.id G
  have hf (x : G) : f x = k • x := rfl
  let K := Nat.card f.ker
  let R := Nat.card f.range
  have hKR : K * R = k*q := by
    rw [show K * R = Nat.card G from AddSubgroup.card_ker_mul_card_range f,
      Nat.card_eq_fintype_card, hG]
  have hK : ¬ q ∣ K := by
    intro hqK
    let _ : Fact q.Prime := ⟨hq⟩
    let _ : Fintype f.ker := Fintype.ofFinite f.ker
    have hh : q ∣ Fintype.card f.ker := by
      simpa only [K, Nat.card_eq_fintype_card] using hqK
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card q hh
    have hx0 : k • x = 0 := by
      apply Subtype.ext
      exact (AddMonoidHom.mem_ker.mp x.property)
    exact hnd (hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx0)
  have hpR (p : ℕ) (hp : p.Prime) (hpD : p ∣ R) : p = q := by
    let _ : Fact p.Prime := ⟨hp⟩
    let _ : Fintype f.range := Fintype.ofFinite f.range
    have hh : p ∣ Fintype.card f.range := by
      simpa only [R, Nat.card_eq_fintype_card] using hpD
    obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hh
    have hx0 : q • x = 0 := by
      obtain ⟨y, hy⟩ := x.property
      apply Subtype.ext
      change q • x.val = 0
      rw [← hy, hf]
      exact hkill y
    exact (Nat.prime_dvd_prime_iff_eq hp hq).mp (hx ▸ addOrderOf_dvd_iff_nsmul_eq_zero.mpr hx0)
  have hqKR : q ∣ K*R := hKR ▸ dvd_mul_left q k
  obtain ⟨r, hr⟩ := (hq.dvd_mul.mp hqKR).resolve_left hK
  have hRp : 0 < R := Nat.card_pos
  have hrp : 0 < r := by
    by_contra! hz
    have hr0 : r = 0 := by omega
    simp [hr0] at hr
    omega
  have hrk : r ∣ k := by
    refine ⟨K, Nat.eq_of_mul_eq_mul_right hq.pos ?_⟩
    calc
      k*q = K*R := hKR.symm
      _ = (r*K)*q := by rw [hr]; ring
  have hrone : r = 1 := by
    by_contra hrne
    have hp : r.minFac.Prime := Nat.minFac_prime hrne
    have hd : r.minFac ∣ r := Nat.minFac_dvd r
    have hpeq := hpR r.minFac hp (hd.trans (hr.symm ▸ dvd_mul_left r q))
    exact hnd (hpeq ▸ hd.trans hrk)
  have hRq : R = q := by simpa only [hrone, mul_one] using hr
  have hKk : K = k := Nat.eq_of_mul_eq_mul_right hq.pos (by simpa only [hRq] using hKR)
  let zeroes := (Finset.univ : Finset G).filter (fun x => k • x = 0)
  have hzeroes : zeroes.card = K := by
    rw [← Fintype.card_coe zeroes]
    let e : zeroes ≃ f.ker :=
      { toFun := fun x => ⟨x, (Finset.mem_filter.mp x.property).2⟩
        invFun := fun x => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.property⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let _ : Fintype f.ker := Fintype.ofFinite f.ker
    rw [Fintype.card_congr e, show K = Nat.card f.ker from rfl, Nat.card_eq_fintype_card]
  let nonzeroes := (Finset.univ : Finset G).filter (fun x => k • x ≠ 0)
  have hsum : zeroes.card + nonzeroes.card = Fintype.card G := by
    simpa only [zeroes, nonzeroes, Finset.card_univ] using
      (Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G)) (fun x => k • x = 0))
  have hnzero : nonzeroes.card = k*(q-1) := by
    rw [hzeroes, hKk, hG] at hsum
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
    omega
  change q*nonzeroes.card = (q-1)*Fintype.card G
  rw [hnzero, hG]
  ring

theorem Conjectures.PrimeCertificateComplexity.UniformCurveHistogram : (by
  classical
  exact
    (∀ (p : ℕ) [Fact p.Prime], 3 < p →
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let order := fun a : ZMod p × ZMod p =>
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)).card

    let trace := fun a => (p : ℤ)+1-order a
    S.card = p^2-p ∧ (∀ a ∈ S, (trace a)^2 ≤ 4*(p : ℤ)) ∧
    ∀ M : Set ℕ, (S.filter (fun a => order a ∈ M)).card =
      ((S.image trace).filter (fun t => (p+1 : ℤ)-t ∈ Set.image (fun n : ℕ => (n : ℤ)) M)).sum
        (fun t => (S.filter (fun a => trace a = t)).card)
    ) ∧
    (∀ (G : Type) [AddCommGroup G] [Fintype G] (q k : ℕ), q.Prime →
     ¬ q ∣ k → Fintype.card G = k*q →
     (∀ x : G, q • (k • x) = 0) ∧
     q * ((Finset.univ : Finset G).filter (fun x => k • x ≠ 0)).card = (q-1)*Fintype.card G)) := by
  classical
  constructor
  · intro p hp hp_large
    dsimp only
    let S := (Finset.univ : Finset (ZMod p × ZMod p)).filter
      (fun a => 4 * a.1 ^ 3 + 27 * a.2 ^ 2 ≠ 0)
    let order := fun a : ZMod p × ZMod p =>
      1 + ((Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)).card
    let trace := fun a => (p : ℤ) + 1 - order a
    change S.card = p^2-p ∧ (∀ a ∈ S, (trace a)^2 ≤ 4*(p : ℤ)) ∧ _
    refine ⟨(Conjectures.PrimeCertificateComplexity.EvenOrderDensity p hp_large).1, ?_, ?_⟩
    · intro a ha
      let W : WeierstrassCurve (ZMod p) := ⟨0,0,0,a.1,a.2⟩
      let _ : W.IsCharNeTwoNF := ⟨rfl,rfl⟩
      have hdisc : 4*a.1^3+27*a.2^2 ≠ 0 := (Finset.mem_filter.mp ha).2
      have h2 : (2 : ZMod p) ≠ 0 := by
        intro h
        exact Nat.not_dvd_of_pos_of_lt (by decide) (show 2 < p by omega)
          ((ZMod.natCast_eq_zero_iff 2 p).mp h)
      have h16 : (-16 : ZMod p) ≠ 0 := by
        convert neg_ne_zero.mpr (pow_ne_zero 4 h2) using 1
        ring
      have hΔ : W.Δ ≠ 0 := by
        rw [WeierstrassCurve.Δ_of_isCharNeTwoNF]
        have he :
            (-64 : ZMod p)*0^3*a.2 + 16*0^2*a.1^2 - 64*a.1^3 -
              432*a.2^2 + 288*0*a.1*a.2 = (-16 : ZMod p)*(4*a.1^3+27*a.2^2) := by ring
        change _ ≠ 0 at hdisc
        change (-64 : ZMod p)*0^3*a.2 + 16*0^2*a.1^2 - 64*a.1^3 -
          432*a.2^2 + 288*0*a.1*a.2 ≠ 0
        rw [he]
        exact mul_ne_zero h16 hdisc
      let _ : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
      let points := (Finset.univ : Finset (ZMod p × ZMod p)).filter
        (fun xy => xy.2 ^ 2 = xy.1 ^ 3 + a.1 * xy.1 + a.2)
      have heq (xy : ZMod p × ZMod p) : xy ∈ points ↔ W.toAffine.Equation xy.1 xy.2 := by
        simp [points, W, WeierstrassCurve.Affine.equation_iff]
      let e : points ≃ {xy : ZMod p × ZMod p // W.toAffine.Equation xy.1 xy.2} :=
        { toFun := fun x => ⟨x, (heq x).mp x.property⟩
          invFun := fun x => ⟨x, (heq x).mpr x.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hsol := Nat.card_congr e
      rw [Nat.card_eq_fintype_card (α := points), Fintype.card_coe] at hsol
      have horder : Nat.card W.toAffine.Point = order a := by
        rw [WeierstrassCurve.Affine.natCard_point_eq_natCard_affineSolutions_add_one, ← hsol]
        exact Nat.add_comm _ _
      have hH := MathlibExt.AlgebraicGeometry.EllipticCurve.ManinTwist.hasse_bound_of_isCharNeTwoNF W
      rw [horder, Nat.card_eq_fintype_card, ZMod.card] at hH
      exact hH
    · intro M
      let A := S.filter (fun a => order a ∈ M)
      let T := (S.image trace).filter
        (fun t => (p+1 : ℤ)-t ∈ Set.image (fun n : ℕ => (n : ℤ)) M)
      change A.card = T.sum (fun t => (S.filter (fun a => trace a = t)).card)
      have hm (a : ZMod p × ZMod p) : (p+1 : ℤ) - trace a = (order a : ℤ) := by
        dsimp only [trace]
        ring
      have hmap : (A : Set (ZMod p × ZMod p)).MapsTo trace T := by
        intro a ha
        have h := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ h.1, ⟨order a, h.2, (hm a).symm⟩⟩
      rw [Finset.card_eq_sum_card_fiberwise hmap]
      refine Finset.sum_congr rfl fun t ht => ?_
      congr 1
      ext a
      constructor
      · intro ha
        have h := Finset.mem_filter.mp ha
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp h.1).1, h.2⟩
      · intro ha
        have h := Finset.mem_filter.mp ha
        obtain ⟨n, hn, he⟩ := (Finset.mem_filter.mp ht).2
        have hn' : n = order a := by
          rw [← h.2, hm a] at he
          change (n : ℤ) = (order a : ℤ) at he
          exact_mod_cast he
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h.1, hn' ▸ hn⟩, h.2⟩
  · intros
    apply groupCount <;> assumption
