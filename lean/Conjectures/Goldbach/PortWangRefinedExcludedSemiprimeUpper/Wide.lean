import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarPack
import Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarComplete

/- WidePack -/
section

/-! On the upper frequency interval the full right group can be retained.
We use the room lemma of the Goldbach-Proofs contributors in
PortWangRefinedOccupationAsymptoticUpperPremise/StarPackParts.lean and
the greedy allocation of PortWangSieveS1BaseCountLowerPremise/Allocation.lean
(Apache-2.0). -/

open WangS1.Split (Room term_fin mass_append mass_nil)
open private EXBrick.Star.room_bound from Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxStarPackParts

namespace EX

theorem can_pack (ν : ℝ) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045) :
    EXBrick.Sort.CanPack EXBrick.Star.pass 0.5949 ν := by
  intro r
  by_cases ht : ν ≤ 0.39802
  · exact EXBrick.Star.can_pack ν hν ht
  intro v p _ hm
  have hroom : Room v 0.5949 (List.finRange r) := by
    apply EXBrick.Star.room_bound
    intro i hi
    have hi' : i < r := by simpa using hi
    rw [term_fin hi']
    exact p.square ⟨i,hi'⟩
  obtain ⟨l,d,he,hl,hd⟩ := Room.pack (A := ν-0.00002) (B := 0.59492-ν)
    (hroom.mono (by linarith)) (by linarith) (by linarith)
  have hsum : WangS1.Split.mass v (List.finRange r) = WangS1.Split.mass v (l ++ d) :=
    (he.map v).sum_eq
  rw [hsum,mass_append] at hm
  refine ⟨l,[],d,by simpa,?_⟩
  rw [mass_nil]
  have hs : EXBrick.Star.State ν (WangS1.Split.mass v l) 0 (WangS1.Split.mass v d) :=
    ⟨hl,by linarith,by linarith,Or.inl (by linarith)⟩
  exact hs.terminal (by linarith)

end EX

end

/- WideReady -/
section

/-! The passing test and the two parts of the convolution are independent
of the frequency. We specialize the argument of the Goldbach-Proofs
contributors in PortWangRefinedOccupationAsymptoticUpperPremise.HighReady,
which uses WeakChenLi2026S2SieveLower.Certificates and logtrusoul's
RoughSemiprimeJointTenth.SieveWeights (Apache-2.0). -/

open Filter WangSieve
open Wang2.Pack (Weight)
open private Wang2.Layer.tiny_seed_pair from
  Conjectures.Goldbach.WeakChenLi2026S2SieveLower.Certificates
open private EXBrick.High.sum_data from
  Conjectures.Goldbach.PortWangRefinedExcludedSemiprimeUpper.BrickAuxHighReady

namespace EX

theorem wide_ready_of_pack (hpack : ∀ ν : ℝ, 0.024 ≤ ν → ν ≤ 0.4045 →
    EXBrick.Sort.CanPack EXBrick.Star.pass 0.5949 ν) :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
      ∃ h l : Weight, EXBrick.Cert k L (h+l) 6.777 ∧ BB.Pack.Ready k L J h ∧
        Wang2.Pack.Unit L l ∧ Wang2.Pack.Small 1 l ∧ Wang2.Pack.Capped (2^k) 0.49501 l := by
  obtain ⟨η,hη,hη',hseed⟩ :=
    Wang2.Layer.tiny_seed_pair (show (0:ℝ) < 1/10^7 by norm_num)
  obtain ⟨J,hJ,hsort⟩ := EXBrick.Sort.both_ready hη
  refine ⟨J,hJ,?_⟩
  filter_upwards [hsort,EXBrick.High.frame hη,EXBrick.Star.fee_bound hη hη',EXBrick.point_hit,
    eventually_on_block hseed,eventually_on_block EXBrick.High.price] with
    k hsort' hf ht hh hs hc L s
  obtain ⟨f,hrough,hp,hlevel⟩ := hf L s
  obtain ⟨aL,aU,hpair⟩ := hs L s.low
  have packets := fun (ν : ℝ) (hν : 0.024 ≤ ν) (hν' : ν ≤ 0.4045) =>
    hsort' L (le_trans (by decide) s.big) s.low s.high
      (by norm_num : (0.51:ℝ) ≤ 0.5949) (by norm_num) f hrough
      (fun _ h => (band_mem.mp h).2.2.2.1.le) (fun _ h => (band_mem.mp h).2.2.1)
      (hpack ν hν hν') hpair.upper
  obtain ⟨hu,hsm,hb,_,hu',htiny,hb'⟩ := packets 0.024 le_rfl (by norm_num)
  obtain ⟨hunit,hcap⟩ := EXBrick.High.sum_data hu hb hu' hb'
  refine ⟨_,_,?_,⟨hu,hsm,hb,fun ν hn hn' => (packets ν hn hn').2.2.2.1⟩,hu',htiny,hb'⟩
  rw [EXBrick.Sort.line_eq] at hunit hcap ⊢
  obtain ⟨hdiv,h1,hsmall⟩ := EXBrick.High.upper_point s hη hη' f hp hpair EXBrick.Star.pass
  obtain ⟨hpoint,hhit⟩ := hh L s _ hcap hdiv h1
  exact ⟨hunit,hsmall,hpoint,hhit,hc L s.low hη hη' hlevel hpair (ht L s)⟩

theorem wide_ready :
    ∃ J : ℕ, 1 ≤ J ∧ ∀ᶠ k : ℕ in atTop, ∀ L, BB.Blocks.Site k L →
      ∃ h l : Weight, EXBrick.Cert k L (h+l) 6.777 ∧ BB.Pack.Ready k L J h ∧
        Wang2.Pack.Unit L l ∧ Wang2.Pack.Small 1 l ∧ Wang2.Pack.Capped (2^k) 0.49501 l :=
  wide_ready_of_pack can_pack

end EX

end
