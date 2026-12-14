import Conjectures.LonelyRunner.TenOpenFaceCompression.Defs
import Conjectures.LonelyRunner.TenOpenFaceCompression.CandArc

namespace TFace
open CandData Finset

private lemma candPick (P : ℕ → Prop) (C : Finset ℕ) (h : ℕ)
    (hh : ∀ k ∈ C, k < h) (hc : (∃ k < h, P k) → ∃ k ∈ C, P k) :
    ∃ out : Option ℕ, (out = none ↔ ¬ ∃ k < h, P k) ∧
      (∀ k, out = some k → k < h ∧ P k) ∧
      (out = none ↔ ∀ k ∈ C, ¬ P k) ∧ (∀ k, out = some k → k ∈ C) := by
  by_cases hyes : ∃ k < h, P k
  · obtain ⟨k,hk,hg⟩ := hc hyes
    refine ⟨some k,iff_of_false (by simp) (not_not.mpr hyes),?_,
      iff_of_false (by simp) (fun e => e k hk hg),?_⟩
    · intro j hj
      cases Option.some.inj hj
      exact ⟨hh k hk,hg⟩
    · intro j hj
      cases Option.some.inj hj
      exact hk
  · exact ⟨none,iff_of_true rfl hyes,by simp,
      iff_of_true rfl (fun k hk hg => hyes ⟨k,hh k hk,hg⟩),by simp⟩

theorem cand (h : ℕ) (a : Fin 10 → ℕ) (φ : Fin 10 → ℚ) (S : Finset (Fin 10))
    (hh : 0<h) (hc : S.card = 10) (hr : Common h a S) :
    ∃ out, Spec h a φ S out 1 ∧ Dense h a φ S out := by
  obtain ⟨R,q,u,w,hq,dq,hu,hw,inv,hR⟩ := hr
  let X := fun z i => x h a φ i z
  let A := fun z => pool q R S (X z)
  let K := fun z t => (z + 60 * (w * t)) % h
  let C := (range (Nat.gcd 60 h)).biUnion (fun z => (A z).image (K z))
  have ha (z : ℕ) : (A z).card ≤ 611 :=
    pool_card _ _ _ _ fun i hi => (hR i hi).2.1
  have cb : C.card ≤ 60*611 := by
    apply card_biUnion_le.trans
    calc
      _ ≤ ∑ _ ∈ range (Nat.gcd 60 h), (611:ℕ) :=
        sum_le_sum fun z _ => card_image_le.trans (ha z)
      _ ≤ 60*611 := by
        rw [sum_const,card_range,smul_eq_mul]
        exact Nat.mul_le_mul_right _ (Nat.le_of_dvd (by decide) (Nat.gcd_dvd_left ..))
  have ch (k : ℕ) (hk : k ∈ C) : k < h := by
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hk
    obtain ⟨t,_,rfl⟩ := mem_image.mp hz
    exact Nat.mod_lt _ hh
  have eq (i : Fin 10) (hi : i ∈ S) (z k : ℕ) :
      good h a φ i ((z+60*k) % h) ↔ cutGood (X z i + (R i:ℚ)*(u*k % q:ℕ)/q) := by
    have e := changePhase (B := 60) (a := a i) (s := R i) (u := u) (φ i) hh hq
      (by simpa only [Nat.cast_ofNat] using (hR i hi).2.2) z k
    unfold good x cutGood X
    rw [e,Int.fract_fract_add]
    rfl
  have incl : (∃ k < h, ok h a φ S k) → ∃ k ∈ C, ok h a φ S k := by
    rintro ⟨j,hj,goodj⟩
    obtain ⟨z,hz,k,rfl⟩ := cover (B := 60) hh hj
    obtain ⟨l,hl,hlt,okl⟩ := pool_ok (R:=R) (S:=S) (x:=X z)
      (Nat.mod_lt (u*k) hq) (fun i hi => (hR i hi).1)
      (fun i hi => (eq i hi z k).mp (goodj i hi))
    refine ⟨K z l,mem_biUnion.mpr ⟨z,mem_range.mpr hz,mem_image.mpr ⟨l,hl,rfl⟩⟩,?_⟩
    intro i hi
    apply (eq i hi z (w*l)).mpr
    have he : u * (w*l) % q = l := by
      have e : u*w ≡ 1 [MOD q] := inv
      rw [← mul_assoc,(e.mul_right l : u*w*l % q = 1*l % q),one_mul,Nat.mod_eq_of_lt hlt]
    rw [he]
    exact okl i hi
  obtain ⟨out,h1,h2,h3,h4⟩ := candPick _ C h ch incl
  refine ⟨out,⟨h1,h2,by rw [hc]; decide⟩,⟨R,q,u,w,hq,dq,hu,hw,inv,hR,?_⟩⟩
  simp only [Finset.bind_def,Finset.pure_def,Finset.sup_eq_biUnion,
    Finset.biUnion_singleton,Finset.image_image,Function.comp_def]
  exact ⟨ha,cb,h3,h4⟩

end TFace
