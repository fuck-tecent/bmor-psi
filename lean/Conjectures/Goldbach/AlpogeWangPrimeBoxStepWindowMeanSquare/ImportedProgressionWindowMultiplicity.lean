import Mathlib

-- SPDX-License-Identifier: Apache-2.0
-- Upstream source: AlpogeWangPrimeBoxProgressionWindowMultiplicity
-- Goldbach-Proofs main commit e566975a98d26f0d0ef4d6a7684b852853c52794; author stardustlc666.
-- Original source SHA256 9365bce759f80667af6ccd2168dcc50dcd2708271563ba6b4c3ded3afc854341.
-- Adapted with task-local names.
open Finset
theorem Conjectures.Goldbach.StepWindowOwnedProgressionWindowMultiplicity : (by
  classical
  exact
    ∀ (d H : ℕ) [NeZero d] (R : Finset (ZMod d)) (a : ℤ →₀ ℂ),
      (∑' s : ℤ, ∑ r ∈ R,
        ‖∑ j ∈ Finset.range (d*H),
          if (((s+(j : ℤ) : ℤ) : ZMod d) = r) then a (s+(j : ℤ)) else 0‖^2) =
        (d : ℝ) * ∑' s : ℤ,
          if (s : ZMod d) ∈ R then
            ‖∑ j ∈ Finset.range H, a (s+(d : ℤ)*(j : ℤ))‖^2
          else 0) := by
  classical
  intro d H _ R a
  let cls (s:ℤ) (b:ℕ) : ZMod d := (s:ZMod d)+(b:ZMod d)
  have inj (s:ℤ) {b c:ℕ} (hb:b<d) (hc:c<d) (h:cls s b=cls s c) : b=c := by
    have eq : (b:ZMod d)=(c:ZMod d) := add_left_cancel h
    simpa only [ZMod.val_natCast,Nat.mod_eq_of_lt hb,Nat.mod_eq_of_lt hc] using congrArg ZMod.val eq
  let win (s:ℤ) (r:ZMod d) (K:ℕ) := ∑ j ∈ range (d*K), if ((s+(j:ℤ):ℤ):ZMod d)=r then a (s+j) else 0
  have one (s:ℤ) (b:ℕ) (hb:b<d) (K:ℕ) :
      win s (cls s b) K = ∑ j ∈ range K,a (s+b+(d:ℤ)*(j:ℤ)) := by
    induction K with
    | zero => simp [win]
    | succ K ih =>
      dsimp only [win] at ih ⊢
      rw [Nat.mul_succ,sum_range_add,ih,sum_range_succ]
      congr 1
      have key (j:ℕ) : ((s+((d*K+j:ℕ):ℤ):ℤ):ZMod d)=cls s j := by
        dsimp only [cls]; push_cast; simp
      rw [sum_eq_single b]
      · rw [key,if_pos rfl]; push_cast; congr 1; ring
      · intro j hj hn
        rw [key,if_neg (fun he => hn (inj s (mem_range.mp hj) hb he))]
      · simp [mem_range.mpr hb]
  let g (s:ℤ) := if (s:ZMod d) ∈ R then ‖∑ j ∈ range H,a (s+(d:ℤ)*(j:ℤ))‖^2 else 0
  have expand (s:ℤ) : (∑ r ∈ R, ‖win s r H‖^2) = ∑ b ∈ range d,g (s+b) := by
    let good := (range d).filter (fun b => cls s b ∈ R)
    have eq : good.image (cls s) = R := by
      ext r
      constructor
      · rintro hr; obtain ⟨b,hb,rfl⟩ := mem_image.mp hr
        exact (mem_filter.mp hb).2
      · intro hr
        let b := (r-(s:ZMod d)).val
        have he : cls s b=r := by dsimp only [cls,b]; rw [ZMod.natCast_zmod_val]; abel
        exact mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _),he ▸ hr⟩,he⟩
    conv_lhs => rw [←eq,sum_image (fun i hi j hj h => inj s (mem_range.mp (mem_filter.mp hi).1) (mem_range.mp (mem_filter.mp hj).1) h)]
    calc
      _ = ∑ b ∈ good,‖∑ j ∈ range H,a (s+b+(d:ℤ)*(j:ℤ))‖^2 := sum_congr rfl fun b hb => by rw [one s b (mem_range.mp (mem_filter.mp hb).1)]
      _ = _ := by dsimp only [good,g,cls]; rw [sum_filter]; push_cast; rfl
  have hg : Summable g := by
    apply summable_of_ne_finset_zero (s:=a.support.biUnion (fun n => (range H).image (fun j:ℕ => n-(d:ℤ)*(j:ℤ))))
    intro s hs
    have zer (j:ℕ) (hj:j ∈ range H) : a (s+(d:ℤ)*(j:ℤ))=0 := by
      by_contra hn
      exact hs (mem_biUnion.mpr ⟨_,Finsupp.mem_support_iff.mpr hn,mem_image.mpr ⟨j,hj,by abel⟩⟩)
    simp only [g,sum_eq_zero zer,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,ite_self]
  change (∑' s:ℤ,∑ r ∈ R,‖win s r H‖^2) = (d:ℝ)*∑' s:ℤ,g s
  simp_rw [expand]
  have hs (b:ℕ) : Summable (fun s:ℤ => g (s+(b:ℤ))) := (Equiv.addRight (b:ℤ)).summable_iff.mpr hg
  rw [Summable.tsum_finsetSum (fun (b:ℕ) (_:b ∈ range d) => hs b)]
  have shift (b:ℕ) : (∑' s:ℤ,g (s+(b:ℤ)))=∑' s:ℤ,g s := (Equiv.addRight (b:ℤ)).tsum_eq g
  simp_rw [shift]
  simp
