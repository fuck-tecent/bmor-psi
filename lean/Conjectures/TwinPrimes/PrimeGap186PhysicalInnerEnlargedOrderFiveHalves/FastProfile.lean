import Conjectures.Cuts.Refute0b096fba4ae6723cfe9221c7.PrimeGap186.GridRateCore

open PrimeGap186 Physical186 Physical186.SourceCertificate
open Physical186.SourceCertificate.Jets Physical186.SourceCertificate.Symbols Physical186.Coarse
open PackedNat
namespace Trim186
noncomputable section

def prof (f : Family) (k first len : ℕ) : Row :=
  let a := Swift.profileFast len 226 72 (Swift.between first len (f.raw k))
    (Swift.between first len FiberTable.directGUp)
  ⟨a,digitSum lanes a,len⟩

set_option maxHeartbeats 0 in
theorem prof_eq {f : Family} (hf : f.Bounded) {k first len : ℕ}
    (hk : k ≤ f.channels) (hl : 0 < len) (hn : first+len ≤ N) :
    prof f k first len = leanProfile first len (f.raw k) := by
  have hx (i : ℕ) (hi : i<len) :
      get lanes (Swift.between first len (f.raw k)) i < 2^226 := by
    rw [Swift.between_get first len _ hi]
    exact ((hf k hk).1 _ (by omega)).trans_lt (by decide)
  have hq (i : ℕ) (hi : i<len) :
      get lanes (Swift.between first len FiberTable.directGUp) i < 2^69 := by
    rw [Swift.between_get first len _ hi,show lanes=480 by decide,FiberTable.directGUp_get (by omega)]
    exact (Nat.add_le_add_right (FiberTable.G_le (by omega : first+i<N)) 1).trans_lt (by decide)
  have hlen : len ≤ 2^17 := by
    have : N ≤ 2^17 := by decide
    omega
  have key : Swift.profileFast len 226 72 (Swift.between first len (f.raw k))
      (Swift.between first len FiberTable.directGUp) =
      zipFields lanes lanes (fun _ x g => leanEntry x g) 17 len first
        (f.raw k >>> (lanes*first)) (FiberTable.directGUp >>> (lanes*first)) := by
    rw [Swift.profileFast_eq (by decide) (by decide) hx hq, zipFields_eq hl hlen]
    unfold pack
    apply Finset.sum_congr rfl
    intro i hi
    have hi' := Finset.mem_range.mp hi
    dsimp only
    rw [Swift.between_get first len _ hi',Swift.between_get first len _ hi',
        get_shiftRight,get_shiftRight]
    rfl
  unfold prof leanProfile
  rw [key]

def orders (f : Family) (k first stop e : ℕ) :=
  if k ≤ f.channels ∧ first < stop ∧ stop ≤ N then
    leanPowers stop e (shifted lanes first (prof f k first (stop-first)))
  else leanOrders f k first stop e

theorem orders_eq {f : Family} (hf : f.Bounded) (k first stop e : ℕ) :
    orders f k first stop e = leanOrders f k first stop e := by
  unfold orders
  split
  · next h =>
    rw [prof_eq hf h.1 (by omega) (by omega)]
    rfl
  · rfl

def fastList (f : Family) (as : List RankAtom) : List Stored :=
  let (l₀,r₀,k₀) := layout 0 as
  let (l₁,r₁,k₁) := layout 1 as
  let (l₂,r₂,k₂) := layout 2 as
  let (l₃,r₃,k₃) := layout 3 as
  let x₀ := orders f 0 l₀ r₀ k₀
  let x₁ := orders f 1 l₁ r₁ k₁
  let x₂ := orders f 2 l₂ r₂ k₂
  let x₃ := orders f 3 l₃ r₃ k₃
  as.map fun a =>
    let x := if a.channel=0 then x₀ else if a.channel=1 then x₁ else if a.channel=2 then x₂ else x₃
    restrict a.offset a.length (x.getD a.power zero)


def atoms (f : Family) (b : Block) (i : ℕ) := (fastList f b.atoms).getD i Stored.empty

theorem atoms_eq {f : Family} (hf : f.Bounded) (b : Block) :
    atoms f b = f.storage b.atoms := by
  rw [← leanAtom_eq f b]
  funext i
  simp only [atoms,leanAtom,fastList,leanList,orders_eq hf]

end
end Trim186
