import Conjectures.Goldbach.GmUnsmoothPsiAp
import Mathlib
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.HistogramTools
import Conjectures.Cuts.Task0ad539d62a93ecfbfe274a9d.Parameters

namespace PrimePowerAP.CertificateNumbers

abbrev xb7aafbc57edd : Nat := 0x6700000000000000000000000000000000000000000000000000000000005e00000000000000000000000000000000000000000000000000000000005b00000000000000000000000000000000000000000000000000000001885100000000000000000000000000000000000000000000000000000001744b00000000000000000000000000000000000000000000000000000001544600000000000000000000000000000000000000000000000000000661404300000000000000000000000000000000000000000000000000194520f833000000000000000000000000000000000000000000000000641704a0e42d00000000000000000000000000000000000000000000000061164470d82b00000000000000000000000000000000000000000000000058150420c8270000000000000000000000000000000000000000000001a056138400bc250000000000000000000000000000000000000000000001804d1203a0a81f000000000000000000000000000000000000000017c5a13c410f02e0801a000000000000000000000000000000000000006314c4c110380d426070150000000000000000000000000000000000018c57124450f4310b02105c110000000000000000000000000000000005f14c490fc3b0d02808c1b0480d0000000000000000000000000000000005a130450ec370c024088190400b0000000000000000000000000000681804f1103d0d0300a41e074140380a000000000000000000001906116056134410e0310a024078180580f0240600000000000000000065170591504e1203c0d42c08c220741604c0c01c050000000000000001985212847108400e82e0982106c190500f03008010030000000062174551403e0e4360c82f0a82007017048100380901c040080119c5e16c5112c4610c330b42b09c2507c1a054110340b028060140300400

end PrimePowerAP.CertificateNumbers

noncomputable section
namespace PrimePowerAP.FourPole

open Real Complex Finset Filter Metric Set MeasureTheory ArithmeticFunction
open scoped BigOperators Topology Classical
open Conjectures.Goldbach.GmUnsmoothPsiApAux

-- Analytic estimates adapted from Conjectures.Cuts.Task6a9f17c7684bbd0ea37dee19.
def muStep : ℕ → ℕ → ℕ → ℤ → ℤ
  | 0, _, n, acc => if 1 < n then -acc else acc
  | fuel + 1, p, n, acc =>
    if n < p * p then (if 1 < n then -acc else acc)
    else if Nat.mod n p = 0 then
      let m := n / p
      if Nat.mod m p = 0 then 0 else muStep fuel (p + 1) m (-acc)
    else muStep fuel (p + 1) n acc

def muComp (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 1 else muStep 12 2 n 1

def phiPrimComp (f : ℕ) : ℤ :=
  ∑ k ∈ f.divisors, muComp (f / k) * (k.totient : ℤ)

def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

def avgQHi1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let num : ℤ := ∑ f ∈ d.divisors,
    if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)
  ceilDiv num.toNat ph

def primeAvgHi1e6 (d : ℕ) : ℕ :=
  let ph := d.totient
  let tot := ∑ p ∈ d.divisors.filter Nat.Prime,
    if 2 < (divOut p 7 d).totient then
      let c := (divOut p 7 d).totient - 2
      let s := ceilDiv (1227 * 10 ^ 6) (10 * (131 * p - 100)) +
               ceilDiv (573 * 10 ^ 6) (1000 * (p ^ 3 - 1)) +
               ceilDiv ((937 + 1747) * 10 ^ 6) (1000 * (p ^ 8 - 1))
      c * logHi p * s
    else 0
  ceilDiv tot (ph * 10 ^ 6)

def checkSlabD (xl xr d : ℕ) : Bool :=
  let ph := d.totient
  let c := 4 * ph
  let sx_lo := Nat.sqrt xl
  let sx_hi := isqrtHi xr
  let target := (sx_lo * 10 ^ 12) / (3361 * logHi xl)
  let Q := avgQHi1e6 d
  let P := primeAvgHi1e6 d
  let L_hi := logHi (2 * sx_hi) - logLo c
  let t_quad := ceilDiv (159156 * L_hi * L_hi + 318311 * Q * L_hi) (10 ^ 12)
  let t_linQ := ceilDiv (628000 * Q) (10 ^ 6)
  let t_pole := ceilDiv 6688676 ph
  let t_linL := (486500 * L_hi) / (10 ^ 6)
  let Z_core := t_quad + t_linQ + t_pole + P - t_linL - 728600
  let Z_tot := Z_core + ceilDiv (55 * c * Z_core) (100 * sx_lo)
  let extra := ceilDiv (50150000 + 7 * logHi xr) sx_lo
  let smooth := 4000000 + ceilDiv (4800000 * c) sx_lo
  decide (
    (d.divisors.filter Nat.Prime).card ≤ 2 ∧
    0 ≤ (∑ f ∈ d.divisors, if 0 ≤ phiPrimComp f then phiPrimComp f * (logHi f : ℤ) else phiPrimComp f * (logLo f : ℤ)) ∧
    logLo c ≤ logHi (2 * sx_hi) ∧
    t_linL + 728600 ≤ t_quad + t_linQ + t_pole + P ∧
    Z_tot + extra + smooth ≤ target)

def slabs : ℕ → List (ℕ × ℕ)
  | 9 => [(9430000000000, 9467000000000),
      (9467000000000, 9735000000000),
      (9735000000000, 11887000000000),
      (11887000000000, 51165000000000),
      (51165000000000, 110000000000000)]
  | 25 => [(9090000000000, 9140000000000),
      (9140000000000, 9500000000000),
      (9500000000000, 12484000000000),
      (12484000000000, 91321000000000),
      (91321000000000, 110000000000000)]
  | 27 => [(9210000000000, 9242000000000),
      (9242000000000, 9471000000000),
      (9471000000000, 11263000000000),
      (11263000000000, 39312000000000),
      (39312000000000, 110000000000000)]
  | 49 => [(9040000000000, 9082000000000),
      (9082000000000, 9382000000000),
      (9382000000000, 11796000000000),
      (11796000000000, 61658000000000),
      (61658000000000, 110000000000000)]
  | _ => []


theorem slabs_checked :
    ∀ q ∈ [9, 25, 27, 49], ∀ s ∈ slabs q,
      9000000000000 ≤ s.1 ∧ checkSlabD s.1 s.2 q = true := by decide +kernel

theorem slabs_cover {q n : ℕ} (hq : q = 9 ∨ q = 25 ∨ q = 27 ∨ q = 49)
    (h : threshold q ≤ n) (hh : n ≤ 110000000000000) :
    ∃ s ∈ slabs q, s.1 ≤ n ∧ n ≤ s.2 := by
  rcases hq with rfl | rfl | rfl | rfl
  · change 9430000000000 ≤ n at h
    by_cases u0 : n ≤ 9467000000000
    · exact ⟨(9430000000000, 9467000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9735000000000
    · exact ⟨(9467000000000, 9735000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11887000000000
    · exact ⟨(9735000000000, 11887000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 51165000000000
    · exact ⟨(11887000000000, 51165000000000), by decide, by omega, by omega⟩
    exact ⟨(51165000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9090000000000 ≤ n at h
    by_cases u0 : n ≤ 9140000000000
    · exact ⟨(9090000000000, 9140000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9500000000000
    · exact ⟨(9140000000000, 9500000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 12484000000000
    · exact ⟨(9500000000000, 12484000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 91321000000000
    · exact ⟨(12484000000000, 91321000000000), by decide, by omega, by omega⟩
    exact ⟨(91321000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9210000000000 ≤ n at h
    by_cases u0 : n ≤ 9242000000000
    · exact ⟨(9210000000000, 9242000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9471000000000
    · exact ⟨(9242000000000, 9471000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11263000000000
    · exact ⟨(9471000000000, 11263000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 39312000000000
    · exact ⟨(11263000000000, 39312000000000), by decide, by omega, by omega⟩
    exact ⟨(39312000000000, 110000000000000), by decide, by omega, by omega⟩
  · change 9040000000000 ≤ n at h
    by_cases u0 : n ≤ 9082000000000
    · exact ⟨(9040000000000, 9082000000000), by decide, by omega, by omega⟩
    by_cases u1 : n ≤ 9382000000000
    · exact ⟨(9082000000000, 9382000000000), by decide, by omega, by omega⟩
    by_cases u2 : n ≤ 11796000000000
    · exact ⟨(9382000000000, 11796000000000), by decide, by omega, by omega⟩
    by_cases u3 : n ≤ 61658000000000
    · exact ⟨(11796000000000, 61658000000000), by decide, by omega, by omega⟩
    exact ⟨(61658000000000, 110000000000000), by decide, by omega, by omega⟩

end PrimePowerAP.FourPole
end

namespace PrimePowerAP.CommonBands
open FineGeometry SharedBand

set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14464k7 : Cache ((collect FineGeometry.Nine.source 7 14464).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14464k7 : valid FineGeometry.Nine.source 7 14464 eb14464k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14464k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14464)) eb14464k7.val (endValue FineGeometry.Nine.source 7 14464)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14464) (by decide) FineGeometry.Nine.source eb14464k7 singleInputb14464k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14464k7 := input (q:=9) (k:=7) (t:=14464) (by decide) FineGeometry.Nine.source eb14464k7 vb14464k7 singleInputb14464k7
private noncomputable abbrev originalhb14464k7 := coarsen b14464k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14464k7 : Cache (originalhb14464k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14464k7 : Cache (originalhb14464k7.data) := by
  refine SinglePair.cached b14464k7 ehb14464k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14464k7 := memo originalhb14464k7 ehb14464k7 vhb14464k7
private noncomputable abbrev originalub14464k7 := coarsen hb14464k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14464k7 : Cache (originalub14464k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14464k7 : Cache (originalub14464k7.data) := by
  refine SinglePair.cached hb14464k7 eub14464k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14464k7 := memo originalub14464k7 eub14464k7 vub14464k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14592k7 : Cache ((collect FineGeometry.Nine.source 7 14592).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14592k7 : valid FineGeometry.Nine.source 7 14592 eb14592k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14592k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14592)) eb14592k7.val (endValue FineGeometry.Nine.source 7 14592)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14592) (by decide) FineGeometry.Nine.source eb14592k7 singleInputb14592k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14592k7 := input (q:=9) (k:=7) (t:=14592) (by decide) FineGeometry.Nine.source eb14592k7 vb14592k7 singleInputb14592k7
private noncomputable abbrev originalhb14592k7 := coarsen b14592k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14592k7 : Cache (originalhb14592k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14592k7 : Cache (originalhb14592k7.data) := by
  refine SinglePair.cached b14592k7 ehb14592k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14592k7 := memo originalhb14592k7 ehb14592k7 vhb14592k7
private noncomputable abbrev originalub14592k7 := coarsen hb14592k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14592k7 : Cache (originalub14592k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14592k7 : Cache (originalub14592k7.data) := by
  refine SinglePair.cached hb14592k7 eub14592k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14592k7 := memo originalub14592k7 eub14592k7 vub14592k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14720k7 : Cache ((collect FineGeometry.Nine.source 7 14720).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14720k7 : valid FineGeometry.Nine.source 7 14720 eb14720k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14720k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14720)) eb14720k7.val (endValue FineGeometry.Nine.source 7 14720)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14720) (by decide) FineGeometry.Nine.source eb14720k7 singleInputb14720k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14720k7 := input (q:=9) (k:=7) (t:=14720) (by decide) FineGeometry.Nine.source eb14720k7 vb14720k7 singleInputb14720k7
private noncomputable abbrev originalhb14720k7 := coarsen b14720k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14720k7 : Cache (originalhb14720k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14720k7 : Cache (originalhb14720k7.data) := by
  refine SinglePair.cached b14720k7 ehb14720k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14720k7 := memo originalhb14720k7 ehb14720k7 vhb14720k7
private noncomputable abbrev originalub14720k7 := coarsen hb14720k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14720k7 : Cache (originalub14720k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14720k7 : Cache (originalub14720k7.data) := by
  refine SinglePair.cached hb14720k7 eub14720k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14720k7 := memo originalub14720k7 eub14720k7 vub14720k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14848k7 : Cache ((collect FineGeometry.Nine.source 7 14848).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14848k7 : valid FineGeometry.Nine.source 7 14848 eb14848k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14848k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14848)) eb14848k7.val (endValue FineGeometry.Nine.source 7 14848)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14848) (by decide) FineGeometry.Nine.source eb14848k7 singleInputb14848k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14848k7 := input (q:=9) (k:=7) (t:=14848) (by decide) FineGeometry.Nine.source eb14848k7 vb14848k7 singleInputb14848k7
private noncomputable abbrev originalhb14848k7 := coarsen b14848k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14848k7 : Cache (originalhb14848k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14848k7 : Cache (originalhb14848k7.data) := by
  refine SinglePair.cached b14848k7 ehb14848k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14848k7 := memo originalhb14848k7 ehb14848k7 vhb14848k7
private noncomputable abbrev originalub14848k7 := coarsen hb14848k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14848k7 : Cache (originalub14848k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14848k7 : Cache (originalub14848k7.data) := by
  refine SinglePair.cached hb14848k7 eub14848k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14848k7 := memo originalub14848k7 eub14848k7 vub14848k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb14976k7 : Cache ((collect FineGeometry.Nine.source 7 14976).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb14976k7 : valid FineGeometry.Nine.source 7 14976 eb14976k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb14976k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 14976)) eb14976k7.val (endValue FineGeometry.Nine.source 7 14976)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=14976) (by decide) FineGeometry.Nine.source eb14976k7 singleInputb14976k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b14976k7 := input (q:=9) (k:=7) (t:=14976) (by decide) FineGeometry.Nine.source eb14976k7 vb14976k7 singleInputb14976k7
private noncomputable abbrev originalhb14976k7 := coarsen b14976k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb14976k7 : Cache (originalhb14976k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb14976k7 : Cache (originalhb14976k7.data) := by
  refine SinglePair.cached b14976k7 ehb14976k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb14976k7 := memo originalhb14976k7 ehb14976k7 vhb14976k7
private noncomputable abbrev originalub14976k7 := coarsen hb14976k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub14976k7 : Cache (originalub14976k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub14976k7 : Cache (originalub14976k7.data) := by
  refine SinglePair.cached hb14976k7 eub14976k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub14976k7 := memo originalub14976k7 eub14976k7 vub14976k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb15104k7 : Cache ((collect FineGeometry.Nine.source 7 15104).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb15104k7 : valid FineGeometry.Nine.source 7 15104 eb15104k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15104k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 15104)) eb15104k7.val (endValue FineGeometry.Nine.source 7 15104)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=15104) (by decide) FineGeometry.Nine.source eb15104k7 singleInputb15104k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15104k7 := input (q:=9) (k:=7) (t:=15104) (by decide) FineGeometry.Nine.source eb15104k7 vb15104k7 singleInputb15104k7
private noncomputable abbrev originalhb15104k7 := coarsen b15104k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb15104k7 : Cache (originalhb15104k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb15104k7 : Cache (originalhb15104k7.data) := by
  refine SinglePair.cached b15104k7 ehb15104k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb15104k7 := memo originalhb15104k7 ehb15104k7 vhb15104k7
private noncomputable abbrev originalub15104k7 := coarsen hb15104k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub15104k7 : Cache (originalub15104k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub15104k7 : Cache (originalub15104k7.data) := by
  refine SinglePair.cached hb15104k7 eub15104k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub15104k7 := memo originalub15104k7 eub15104k7 vub15104k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb15232k7 : Cache ((collect FineGeometry.Nine.source 7 15232).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb15232k7 : valid FineGeometry.Nine.source 7 15232 eb15232k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15232k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 15232)) eb15232k7.val (endValue FineGeometry.Nine.source 7 15232)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=15232) (by decide) FineGeometry.Nine.source eb15232k7 singleInputb15232k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15232k7 := input (q:=9) (k:=7) (t:=15232) (by decide) FineGeometry.Nine.source eb15232k7 vb15232k7 singleInputb15232k7
private noncomputable abbrev originalhb15232k7 := coarsen b15232k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb15232k7 : Cache (originalhb15232k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb15232k7 : Cache (originalhb15232k7.data) := by
  refine SinglePair.cached b15232k7 ehb15232k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb15232k7 := memo originalhb15232k7 ehb15232k7 vhb15232k7
private noncomputable abbrev originalub15232k7 := coarsen hb15232k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub15232k7 : Cache (originalub15232k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub15232k7 : Cache (originalub15232k7.data) := by
  refine SinglePair.cached hb15232k7 eub15232k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub15232k7 := memo originalub15232k7 eub15232k7 vub15232k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb15360k7 : Cache ((collect FineGeometry.Nine.source 7 15360).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb15360k7 : valid FineGeometry.Nine.source 7 15360 eb15360k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15360k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 15360)) eb15360k7.val (endValue FineGeometry.Nine.source 7 15360)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=15360) (by decide) FineGeometry.Nine.source eb15360k7 singleInputb15360k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15360k7 := input (q:=9) (k:=7) (t:=15360) (by decide) FineGeometry.Nine.source eb15360k7 vb15360k7 singleInputb15360k7
private noncomputable abbrev originalhb15360k7 := coarsen b15360k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb15360k7 : Cache (originalhb15360k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb15360k7 : Cache (originalhb15360k7.data) := by
  refine SinglePair.cached b15360k7 ehb15360k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb15360k7 := memo originalhb15360k7 ehb15360k7 vhb15360k7
private noncomputable abbrev originalub15360k7 := coarsen hb15360k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub15360k7 : Cache (originalub15360k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub15360k7 : Cache (originalub15360k7.data) := by
  refine SinglePair.cached hb15360k7 eub15360k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub15360k7 := memo originalub15360k7 eub15360k7 vub15360k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb15488k7 : Cache ((collect FineGeometry.Nine.source 7 15488).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb15488k7 : valid FineGeometry.Nine.source 7 15488 eb15488k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15488k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 15488)) eb15488k7.val (endValue FineGeometry.Nine.source 7 15488)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=15488) (by decide) FineGeometry.Nine.source eb15488k7 singleInputb15488k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15488k7 := input (q:=9) (k:=7) (t:=15488) (by decide) FineGeometry.Nine.source eb15488k7 vb15488k7 singleInputb15488k7
private noncomputable abbrev originalhb15488k7 := coarsen b15488k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb15488k7 : Cache (originalhb15488k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb15488k7 : Cache (originalhb15488k7.data) := by
  refine SinglePair.cached b15488k7 ehb15488k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb15488k7 := memo originalhb15488k7 ehb15488k7 vhb15488k7
private noncomputable abbrev originalub15488k7 := coarsen hb15488k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub15488k7 : Cache (originalub15488k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub15488k7 : Cache (originalub15488k7.data) := by
  refine SinglePair.cached hb15488k7 eub15488k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub15488k7 := memo originalub15488k7 eub15488k7 vub15488k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb15616k7 : Cache ((collect FineGeometry.Nine.source 7 15616).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb15616k7 : valid FineGeometry.Nine.source 7 15616 eb15616k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15616k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 15616)) eb15616k7.val (endValue FineGeometry.Nine.source 7 15616)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=15616) (by decide) FineGeometry.Nine.source eb15616k7 singleInputb15616k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15616k7 := input (q:=9) (k:=7) (t:=15616) (by decide) FineGeometry.Nine.source eb15616k7 vb15616k7 singleInputb15616k7
private noncomputable abbrev originalhb15616k7 := coarsen b15616k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb15616k7 : Cache (originalhb15616k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb15616k7 : Cache (originalhb15616k7.data) := by
  refine SinglePair.cached b15616k7 ehb15616k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb15616k7 := memo originalhb15616k7 ehb15616k7 vhb15616k7
private noncomputable abbrev originalub15616k7 := coarsen hb15616k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub15616k7 : Cache (originalub15616k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub15616k7 : Cache (originalub15616k7.data) := by
  refine SinglePair.cached hb15616k7 eub15616k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub15616k7 := memo originalub15616k7 eub15616k7 vub15616k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb15744k7 : Cache ((collect FineGeometry.Nine.source 7 15744).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb15744k7 : valid FineGeometry.Nine.source 7 15744 eb15744k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15744k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 15744)) eb15744k7.val (endValue FineGeometry.Nine.source 7 15744)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=15744) (by decide) FineGeometry.Nine.source eb15744k7 singleInputb15744k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15744k7 := input (q:=9) (k:=7) (t:=15744) (by decide) FineGeometry.Nine.source eb15744k7 vb15744k7 singleInputb15744k7
private noncomputable abbrev originalhb15744k7 := coarsen b15744k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb15744k7 : Cache (originalhb15744k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb15744k7 : Cache (originalhb15744k7.data) := by
  refine SinglePair.cached b15744k7 ehb15744k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb15744k7 := memo originalhb15744k7 ehb15744k7 vhb15744k7
private noncomputable abbrev originalub15744k7 := coarsen hb15744k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub15744k7 : Cache (originalub15744k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub15744k7 : Cache (originalub15744k7.data) := by
  refine SinglePair.cached hb15744k7 eub15744k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub15744k7 := memo originalub15744k7 eub15744k7 vub15744k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb15872k7 : Cache ((collect FineGeometry.Nine.source 7 15872).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb15872k7 : valid FineGeometry.Nine.source 7 15872 eb15872k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb15872k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 15872)) eb15872k7.val (endValue FineGeometry.Nine.source 7 15872)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=15872) (by decide) FineGeometry.Nine.source eb15872k7 singleInputb15872k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b15872k7 := input (q:=9) (k:=7) (t:=15872) (by decide) FineGeometry.Nine.source eb15872k7 vb15872k7 singleInputb15872k7
private noncomputable abbrev originalhb15872k7 := coarsen b15872k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb15872k7 : Cache (originalhb15872k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb15872k7 : Cache (originalhb15872k7.data) := by
  refine SinglePair.cached b15872k7 ehb15872k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb15872k7 := memo originalhb15872k7 ehb15872k7 vhb15872k7
private noncomputable abbrev originalub15872k7 := coarsen hb15872k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub15872k7 : Cache (originalub15872k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub15872k7 : Cache (originalub15872k7.data) := by
  refine SinglePair.cached hb15872k7 eub15872k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub15872k7 := memo originalub15872k7 eub15872k7 vub15872k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16000k7 : Cache ((collect FineGeometry.Nine.source 7 16000).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16000k7 : valid FineGeometry.Nine.source 7 16000 eb16000k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16000k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16000)) eb16000k7.val (endValue FineGeometry.Nine.source 7 16000)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16000) (by decide) FineGeometry.Nine.source eb16000k7 singleInputb16000k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16000k7 := input (q:=9) (k:=7) (t:=16000) (by decide) FineGeometry.Nine.source eb16000k7 vb16000k7 singleInputb16000k7
private noncomputable abbrev originalhb16000k7 := coarsen b16000k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16000k7 : Cache (originalhb16000k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16000k7 : Cache (originalhb16000k7.data) := by
  refine SinglePair.cached b16000k7 ehb16000k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16000k7 := memo originalhb16000k7 ehb16000k7 vhb16000k7
private noncomputable abbrev originalub16000k7 := coarsen hb16000k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16000k7 : Cache (originalub16000k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16000k7 : Cache (originalub16000k7.data) := by
  refine SinglePair.cached hb16000k7 eub16000k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16000k7 := memo originalub16000k7 eub16000k7 vub16000k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16128k7 : Cache ((collect FineGeometry.Nine.source 7 16128).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16128k7 : valid FineGeometry.Nine.source 7 16128 eb16128k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16128k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16128)) eb16128k7.val (endValue FineGeometry.Nine.source 7 16128)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16128) (by decide) FineGeometry.Nine.source eb16128k7 singleInputb16128k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16128k7 := input (q:=9) (k:=7) (t:=16128) (by decide) FineGeometry.Nine.source eb16128k7 vb16128k7 singleInputb16128k7
private noncomputable abbrev originalhb16128k7 := coarsen b16128k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16128k7 : Cache (originalhb16128k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16128k7 : Cache (originalhb16128k7.data) := by
  refine SinglePair.cached b16128k7 ehb16128k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16128k7 := memo originalhb16128k7 ehb16128k7 vhb16128k7
private noncomputable abbrev originalub16128k7 := coarsen hb16128k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16128k7 : Cache (originalub16128k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16128k7 : Cache (originalub16128k7.data) := by
  refine SinglePair.cached hb16128k7 eub16128k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16128k7 := memo originalub16128k7 eub16128k7 vub16128k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16256k7 : Cache ((collect FineGeometry.Nine.source 7 16256).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16256k7 : valid FineGeometry.Nine.source 7 16256 eb16256k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16256k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16256)) eb16256k7.val (endValue FineGeometry.Nine.source 7 16256)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16256) (by decide) FineGeometry.Nine.source eb16256k7 singleInputb16256k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16256k7 := input (q:=9) (k:=7) (t:=16256) (by decide) FineGeometry.Nine.source eb16256k7 vb16256k7 singleInputb16256k7
private noncomputable abbrev originalhb16256k7 := coarsen b16256k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16256k7 : Cache (originalhb16256k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16256k7 : Cache (originalhb16256k7.data) := by
  refine SinglePair.cached b16256k7 ehb16256k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16256k7 := memo originalhb16256k7 ehb16256k7 vhb16256k7
private noncomputable abbrev originalub16256k7 := coarsen hb16256k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16256k7 : Cache (originalub16256k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16256k7 : Cache (originalub16256k7.data) := by
  refine SinglePair.cached hb16256k7 eub16256k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16256k7 := memo originalub16256k7 eub16256k7 vub16256k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16384k7 : Cache ((collect FineGeometry.Nine.source 7 16384).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16384k7 : valid FineGeometry.Nine.source 7 16384 eb16384k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16384k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16384)) eb16384k7.val (endValue FineGeometry.Nine.source 7 16384)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16384) (by decide) FineGeometry.Nine.source eb16384k7 singleInputb16384k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16384k7 := input (q:=9) (k:=7) (t:=16384) (by decide) FineGeometry.Nine.source eb16384k7 vb16384k7 singleInputb16384k7
private noncomputable abbrev originalhb16384k7 := coarsen b16384k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16384k7 : Cache (originalhb16384k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16384k7 : Cache (originalhb16384k7.data) := by
  refine SinglePair.cached b16384k7 ehb16384k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16384k7 := memo originalhb16384k7 ehb16384k7 vhb16384k7
private noncomputable abbrev originalub16384k7 := coarsen hb16384k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16384k7 : Cache (originalub16384k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16384k7 : Cache (originalub16384k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16384k7 := memo originalub16384k7 eub16384k7 vub16384k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16512k7 : Cache ((collect FineGeometry.Nine.source 7 16512).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16512k7 : valid FineGeometry.Nine.source 7 16512 eb16512k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16512k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16512)) eb16512k7.val (endValue FineGeometry.Nine.source 7 16512)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16512) (by decide) FineGeometry.Nine.source eb16512k7 singleInputb16512k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16512k7 := input (q:=9) (k:=7) (t:=16512) (by decide) FineGeometry.Nine.source eb16512k7 vb16512k7 singleInputb16512k7
private noncomputable abbrev originalhb16512k7 := coarsen b16512k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16512k7 : Cache (originalhb16512k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16512k7 : Cache (originalhb16512k7.data) := by
  refine SinglePair.cached b16512k7 ehb16512k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16512k7 := memo originalhb16512k7 ehb16512k7 vhb16512k7
private noncomputable abbrev originalub16512k7 := coarsen hb16512k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16512k7 : Cache (originalub16512k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16512k7 : Cache (originalub16512k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16512k7 := memo originalub16512k7 eub16512k7 vub16512k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16640k7 : Cache ((collect FineGeometry.Nine.source 7 16640).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16640k7 : valid FineGeometry.Nine.source 7 16640 eb16640k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16640k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16640)) eb16640k7.val (endValue FineGeometry.Nine.source 7 16640)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16640) (by decide) FineGeometry.Nine.source eb16640k7 singleInputb16640k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16640k7 := input (q:=9) (k:=7) (t:=16640) (by decide) FineGeometry.Nine.source eb16640k7 vb16640k7 singleInputb16640k7
private noncomputable abbrev originalhb16640k7 := coarsen b16640k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16640k7 : Cache (originalhb16640k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16640k7 : Cache (originalhb16640k7.data) := by
  refine SinglePair.cached b16640k7 ehb16640k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16640k7 := memo originalhb16640k7 ehb16640k7 vhb16640k7
private noncomputable abbrev originalub16640k7 := coarsen hb16640k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16640k7 : Cache (originalub16640k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16640k7 : Cache (originalub16640k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16640k7 := memo originalub16640k7 eub16640k7 vub16640k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16768k7 : Cache ((collect FineGeometry.Nine.source 7 16768).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16768k7 : valid FineGeometry.Nine.source 7 16768 eb16768k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16768k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16768)) eb16768k7.val (endValue FineGeometry.Nine.source 7 16768)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16768) (by decide) FineGeometry.Nine.source eb16768k7 singleInputb16768k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16768k7 := input (q:=9) (k:=7) (t:=16768) (by decide) FineGeometry.Nine.source eb16768k7 vb16768k7 singleInputb16768k7
private noncomputable abbrev originalhb16768k7 := coarsen b16768k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16768k7 : Cache (originalhb16768k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16768k7 : Cache (originalhb16768k7.data) := by
  refine SinglePair.cached b16768k7 ehb16768k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16768k7 := memo originalhb16768k7 ehb16768k7 vhb16768k7
private noncomputable abbrev originalub16768k7 := coarsen hb16768k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16768k7 : Cache (originalub16768k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16768k7 : Cache (originalub16768k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16768k7 := memo originalub16768k7 eub16768k7 vub16768k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb16896k7 : Cache ((collect FineGeometry.Nine.source 7 16896).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb16896k7 : valid FineGeometry.Nine.source 7 16896 eb16896k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb16896k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 16896)) eb16896k7.val (endValue FineGeometry.Nine.source 7 16896)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=16896) (by decide) FineGeometry.Nine.source eb16896k7 singleInputb16896k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b16896k7 := input (q:=9) (k:=7) (t:=16896) (by decide) FineGeometry.Nine.source eb16896k7 vb16896k7 singleInputb16896k7
private noncomputable abbrev originalhb16896k7 := coarsen b16896k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb16896k7 : Cache (originalhb16896k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb16896k7 : Cache (originalhb16896k7.data) := by
  refine SinglePair.cached b16896k7 ehb16896k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb16896k7 := memo originalhb16896k7 ehb16896k7 vhb16896k7
private noncomputable abbrev originalub16896k7 := coarsen hb16896k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub16896k7 : Cache (originalub16896k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub16896k7 : Cache (originalub16896k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub16896k7 := memo originalub16896k7 eub16896k7 vub16896k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17024k7 : Cache ((collect FineGeometry.Nine.source 7 17024).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17024k7 : valid FineGeometry.Nine.source 7 17024 eb17024k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17024k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17024)) eb17024k7.val (endValue FineGeometry.Nine.source 7 17024)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17024) (by decide) FineGeometry.Nine.source eb17024k7 singleInputb17024k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17024k7 := input (q:=9) (k:=7) (t:=17024) (by decide) FineGeometry.Nine.source eb17024k7 vb17024k7 singleInputb17024k7
private noncomputable abbrev originalhb17024k7 := coarsen b17024k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17024k7 : Cache (originalhb17024k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17024k7 : Cache (originalhb17024k7.data) := by
  refine SinglePair.cached b17024k7 ehb17024k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17024k7 := memo originalhb17024k7 ehb17024k7 vhb17024k7
private noncomputable abbrev originalub17024k7 := coarsen hb17024k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17024k7 : Cache (originalub17024k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17024k7 : Cache (originalub17024k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17024k7 := memo originalub17024k7 eub17024k7 vub17024k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17152k7 : Cache ((collect FineGeometry.Nine.source 7 17152).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17152k7 : valid FineGeometry.Nine.source 7 17152 eb17152k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17152k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17152)) eb17152k7.val (endValue FineGeometry.Nine.source 7 17152)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17152) (by decide) FineGeometry.Nine.source eb17152k7 singleInputb17152k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17152k7 := input (q:=9) (k:=7) (t:=17152) (by decide) FineGeometry.Nine.source eb17152k7 vb17152k7 singleInputb17152k7
private noncomputable abbrev originalhb17152k7 := coarsen b17152k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17152k7 : Cache (originalhb17152k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17152k7 : Cache (originalhb17152k7.data) := by
  refine SinglePair.cached b17152k7 ehb17152k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17152k7 := memo originalhb17152k7 ehb17152k7 vhb17152k7
private noncomputable abbrev originalub17152k7 := coarsen hb17152k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17152k7 : Cache (originalub17152k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17152k7 : Cache (originalub17152k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17152k7 := memo originalub17152k7 eub17152k7 vub17152k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17280k7 : Cache ((collect FineGeometry.Nine.source 7 17280).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17280k7 : valid FineGeometry.Nine.source 7 17280 eb17280k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17280k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17280)) eb17280k7.val (endValue FineGeometry.Nine.source 7 17280)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17280) (by decide) FineGeometry.Nine.source eb17280k7 singleInputb17280k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17280k7 := input (q:=9) (k:=7) (t:=17280) (by decide) FineGeometry.Nine.source eb17280k7 vb17280k7 singleInputb17280k7
private noncomputable abbrev originalhb17280k7 := coarsen b17280k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17280k7 : Cache (originalhb17280k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17280k7 : Cache (originalhb17280k7.data) := by
  refine SinglePair.cached b17280k7 ehb17280k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17280k7 := memo originalhb17280k7 ehb17280k7 vhb17280k7
private noncomputable abbrev originalub17280k7 := coarsen hb17280k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17280k7 : Cache (originalub17280k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17280k7 : Cache (originalub17280k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17280k7 := memo originalub17280k7 eub17280k7 vub17280k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17408k7 : Cache ((collect FineGeometry.Nine.source 7 17408).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17408k7 : valid FineGeometry.Nine.source 7 17408 eb17408k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17408k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17408)) eb17408k7.val (endValue FineGeometry.Nine.source 7 17408)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17408) (by decide) FineGeometry.Nine.source eb17408k7 singleInputb17408k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17408k7 := input (q:=9) (k:=7) (t:=17408) (by decide) FineGeometry.Nine.source eb17408k7 vb17408k7 singleInputb17408k7
private noncomputable abbrev originalhb17408k7 := coarsen b17408k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17408k7 : Cache (originalhb17408k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17408k7 : Cache (originalhb17408k7.data) := by
  refine SinglePair.cached b17408k7 ehb17408k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17408k7 := memo originalhb17408k7 ehb17408k7 vhb17408k7
private noncomputable abbrev originalub17408k7 := coarsen hb17408k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17408k7 : Cache (originalub17408k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17408k7 : Cache (originalub17408k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17408k7 := memo originalub17408k7 eub17408k7 vub17408k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17536k7 : Cache ((collect FineGeometry.Nine.source 7 17536).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17536k7 : valid FineGeometry.Nine.source 7 17536 eb17536k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17536k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17536)) eb17536k7.val (endValue FineGeometry.Nine.source 7 17536)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17536) (by decide) FineGeometry.Nine.source eb17536k7 singleInputb17536k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17536k7 := input (q:=9) (k:=7) (t:=17536) (by decide) FineGeometry.Nine.source eb17536k7 vb17536k7 singleInputb17536k7
private noncomputable abbrev originalhb17536k7 := coarsen b17536k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17536k7 : Cache (originalhb17536k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17536k7 : Cache (originalhb17536k7.data) := by
  refine SinglePair.cached b17536k7 ehb17536k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17536k7 := memo originalhb17536k7 ehb17536k7 vhb17536k7
private noncomputable abbrev originalub17536k7 := coarsen hb17536k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17536k7 : Cache (originalub17536k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17536k7 : Cache (originalub17536k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17536k7 := memo originalub17536k7 eub17536k7 vub17536k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17664k7 : Cache ((collect FineGeometry.Nine.source 7 17664).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17664k7 : valid FineGeometry.Nine.source 7 17664 eb17664k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17664k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17664)) eb17664k7.val (endValue FineGeometry.Nine.source 7 17664)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17664) (by decide) FineGeometry.Nine.source eb17664k7 singleInputb17664k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17664k7 := input (q:=9) (k:=7) (t:=17664) (by decide) FineGeometry.Nine.source eb17664k7 vb17664k7 singleInputb17664k7
private noncomputable abbrev originalhb17664k7 := coarsen b17664k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17664k7 : Cache (originalhb17664k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17664k7 : Cache (originalhb17664k7.data) := by
  refine SinglePair.cached b17664k7 ehb17664k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17664k7 := memo originalhb17664k7 ehb17664k7 vhb17664k7
private noncomputable abbrev originalub17664k7 := coarsen hb17664k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17664k7 : Cache (originalub17664k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17664k7 : Cache (originalub17664k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17664k7 := memo originalub17664k7 eub17664k7 vub17664k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17792k7 : Cache ((collect FineGeometry.Nine.source 7 17792).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17792k7 : valid FineGeometry.Nine.source 7 17792 eb17792k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17792k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17792)) eb17792k7.val (endValue FineGeometry.Nine.source 7 17792)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17792) (by decide) FineGeometry.Nine.source eb17792k7 singleInputb17792k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17792k7 := input (q:=9) (k:=7) (t:=17792) (by decide) FineGeometry.Nine.source eb17792k7 vb17792k7 singleInputb17792k7
private noncomputable abbrev originalhb17792k7 := coarsen b17792k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17792k7 : Cache (originalhb17792k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17792k7 : Cache (originalhb17792k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17792k7 := memo originalhb17792k7 ehb17792k7 vhb17792k7
private noncomputable abbrev originalub17792k7 := coarsen hb17792k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17792k7 : Cache (originalub17792k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17792k7 : Cache (originalub17792k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17792k7 := memo originalub17792k7 eub17792k7 vub17792k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb17920k7 : Cache ((collect FineGeometry.Nine.source 7 17920).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb17920k7 : valid FineGeometry.Nine.source 7 17920 eb17920k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb17920k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 17920)) eb17920k7.val (endValue FineGeometry.Nine.source 7 17920)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=17920) (by decide) FineGeometry.Nine.source eb17920k7 singleInputb17920k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b17920k7 := input (q:=9) (k:=7) (t:=17920) (by decide) FineGeometry.Nine.source eb17920k7 vb17920k7 singleInputb17920k7
private noncomputable abbrev originalhb17920k7 := coarsen b17920k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb17920k7 : Cache (originalhb17920k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb17920k7 : Cache (originalhb17920k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb17920k7 := memo originalhb17920k7 ehb17920k7 vhb17920k7
private noncomputable abbrev originalub17920k7 := coarsen hb17920k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub17920k7 : Cache (originalub17920k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub17920k7 : Cache (originalub17920k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub17920k7 := memo originalub17920k7 eub17920k7 vub17920k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18048k7 : Cache ((collect FineGeometry.Nine.source 7 18048).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18048k7 : valid FineGeometry.Nine.source 7 18048 eb18048k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18048k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18048)) eb18048k7.val (endValue FineGeometry.Nine.source 7 18048)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18048) (by decide) FineGeometry.Nine.source eb18048k7 singleInputb18048k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18048k7 := input (q:=9) (k:=7) (t:=18048) (by decide) FineGeometry.Nine.source eb18048k7 vb18048k7 singleInputb18048k7
private noncomputable abbrev originalhb18048k7 := coarsen b18048k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18048k7 : Cache (originalhb18048k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18048k7 : Cache (originalhb18048k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18048k7 := memo originalhb18048k7 ehb18048k7 vhb18048k7
private noncomputable abbrev originalub18048k7 := coarsen hb18048k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18048k7 : Cache (originalub18048k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18048k7 : Cache (originalub18048k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18048k7 := memo originalub18048k7 eub18048k7 vub18048k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18176k7 : Cache ((collect FineGeometry.Nine.source 7 18176).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18176k7 : valid FineGeometry.Nine.source 7 18176 eb18176k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18176k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18176)) eb18176k7.val (endValue FineGeometry.Nine.source 7 18176)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18176) (by decide) FineGeometry.Nine.source eb18176k7 singleInputb18176k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18176k7 := input (q:=9) (k:=7) (t:=18176) (by decide) FineGeometry.Nine.source eb18176k7 vb18176k7 singleInputb18176k7
private noncomputable abbrev originalhb18176k7 := coarsen b18176k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18176k7 : Cache (originalhb18176k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18176k7 : Cache (originalhb18176k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18176k7 := memo originalhb18176k7 ehb18176k7 vhb18176k7
private noncomputable abbrev originalub18176k7 := coarsen hb18176k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18176k7 : Cache (originalub18176k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18176k7 : Cache (originalub18176k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18176k7 := memo originalub18176k7 eub18176k7 vub18176k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18304k7 : Cache ((collect FineGeometry.Nine.source 7 18304).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18304k7 : valid FineGeometry.Nine.source 7 18304 eb18304k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18304k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18304)) eb18304k7.val (endValue FineGeometry.Nine.source 7 18304)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18304) (by decide) FineGeometry.Nine.source eb18304k7 singleInputb18304k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18304k7 := input (q:=9) (k:=7) (t:=18304) (by decide) FineGeometry.Nine.source eb18304k7 vb18304k7 singleInputb18304k7
private noncomputable abbrev originalhb18304k7 := coarsen b18304k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18304k7 : Cache (originalhb18304k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18304k7 : Cache (originalhb18304k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18304k7 := memo originalhb18304k7 ehb18304k7 vhb18304k7
private noncomputable abbrev originalub18304k7 := coarsen hb18304k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18304k7 : Cache (originalub18304k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18304k7 : Cache (originalub18304k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18304k7 := memo originalub18304k7 eub18304k7 vub18304k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18432k7 : Cache ((collect FineGeometry.Nine.source 7 18432).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18432k7 : valid FineGeometry.Nine.source 7 18432 eb18432k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18432k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18432)) eb18432k7.val (endValue FineGeometry.Nine.source 7 18432)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18432) (by decide) FineGeometry.Nine.source eb18432k7 singleInputb18432k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18432k7 := input (q:=9) (k:=7) (t:=18432) (by decide) FineGeometry.Nine.source eb18432k7 vb18432k7 singleInputb18432k7
private noncomputable abbrev originalhb18432k7 := coarsen b18432k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18432k7 : Cache (originalhb18432k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18432k7 : Cache (originalhb18432k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18432k7 := memo originalhb18432k7 ehb18432k7 vhb18432k7
private noncomputable abbrev originalub18432k7 := coarsen hb18432k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18432k7 : Cache (originalub18432k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18432k7 : Cache (originalub18432k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18432k7 := memo originalub18432k7 eub18432k7 vub18432k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18560k7 : Cache ((collect FineGeometry.Nine.source 7 18560).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18560k7 : valid FineGeometry.Nine.source 7 18560 eb18560k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18560k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18560)) eb18560k7.val (endValue FineGeometry.Nine.source 7 18560)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18560) (by decide) FineGeometry.Nine.source eb18560k7 singleInputb18560k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18560k7 := input (q:=9) (k:=7) (t:=18560) (by decide) FineGeometry.Nine.source eb18560k7 vb18560k7 singleInputb18560k7
private noncomputable abbrev originalhb18560k7 := coarsen b18560k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18560k7 : Cache (originalhb18560k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18560k7 : Cache (originalhb18560k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18560k7 := memo originalhb18560k7 ehb18560k7 vhb18560k7
private noncomputable abbrev originalub18560k7 := coarsen hb18560k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18560k7 : Cache (originalub18560k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18560k7 : Cache (originalub18560k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18560k7 := memo originalub18560k7 eub18560k7 vub18560k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18688k7 : Cache ((collect FineGeometry.Nine.source 7 18688).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18688k7 : valid FineGeometry.Nine.source 7 18688 eb18688k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18688k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18688)) eb18688k7.val (endValue FineGeometry.Nine.source 7 18688)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18688) (by decide) FineGeometry.Nine.source eb18688k7 singleInputb18688k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18688k7 := input (q:=9) (k:=7) (t:=18688) (by decide) FineGeometry.Nine.source eb18688k7 vb18688k7 singleInputb18688k7
private noncomputable abbrev originalhb18688k7 := coarsen b18688k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18688k7 : Cache (originalhb18688k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18688k7 : Cache (originalhb18688k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18688k7 := memo originalhb18688k7 ehb18688k7 vhb18688k7
private noncomputable abbrev originalub18688k7 := coarsen hb18688k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18688k7 : Cache (originalub18688k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18688k7 : Cache (originalub18688k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18688k7 := memo originalub18688k7 eub18688k7 vub18688k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18816k7 : Cache ((collect FineGeometry.Nine.source 7 18816).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18816k7 : valid FineGeometry.Nine.source 7 18816 eb18816k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18816k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18816)) eb18816k7.val (endValue FineGeometry.Nine.source 7 18816)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18816) (by decide) FineGeometry.Nine.source eb18816k7 singleInputb18816k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18816k7 := input (q:=9) (k:=7) (t:=18816) (by decide) FineGeometry.Nine.source eb18816k7 vb18816k7 singleInputb18816k7
private noncomputable abbrev originalhb18816k7 := coarsen b18816k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18816k7 : Cache (originalhb18816k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18816k7 : Cache (originalhb18816k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18816k7 := memo originalhb18816k7 ehb18816k7 vhb18816k7
private noncomputable abbrev originalub18816k7 := coarsen hb18816k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18816k7 : Cache (originalub18816k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18816k7 : Cache (originalub18816k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18816k7 := memo originalub18816k7 eub18816k7 vub18816k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb18944k7 : Cache ((collect FineGeometry.Nine.source 7 18944).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb18944k7 : valid FineGeometry.Nine.source 7 18944 eb18944k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb18944k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 18944)) eb18944k7.val (endValue FineGeometry.Nine.source 7 18944)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=18944) (by decide) FineGeometry.Nine.source eb18944k7 singleInputb18944k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b18944k7 := input (q:=9) (k:=7) (t:=18944) (by decide) FineGeometry.Nine.source eb18944k7 vb18944k7 singleInputb18944k7
private noncomputable abbrev originalhb18944k7 := coarsen b18944k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb18944k7 : Cache (originalhb18944k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb18944k7 : Cache (originalhb18944k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb18944k7 := memo originalhb18944k7 ehb18944k7 vhb18944k7
private noncomputable abbrev originalub18944k7 := coarsen hb18944k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub18944k7 : Cache (originalub18944k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub18944k7 : Cache (originalub18944k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub18944k7 := memo originalub18944k7 eub18944k7 vub18944k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19072k7 : Cache ((collect FineGeometry.Nine.source 7 19072).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private theorem singleInputb19072k7 : valid FineGeometry.Nine.source 7 19072 eb19072k7.val=true := by decide +kernel
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19072k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19072)) eb19072k7.val (endValue FineGeometry.Nine.source 7 19072)) := by
  refine SingleFlag.restore (q:=9) (k:=7) (t:=19072) (by decide) FineGeometry.Nine.source eb19072k7 singleInputb19072k7 (by decide +kernel) ?_
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19072k7 := input (q:=9) (k:=7) (t:=19072) (by decide) FineGeometry.Nine.source eb19072k7 vb19072k7 singleInputb19072k7
private noncomputable abbrev originalhb19072k7 := coarsen b19072k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19072k7 : Cache (originalhb19072k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19072k7 : Cache (originalhb19072k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19072k7 := memo originalhb19072k7 ehb19072k7 vhb19072k7
private noncomputable abbrev originalub19072k7 := coarsen hb19072k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19072k7 : Cache (originalub19072k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19072k7 : Cache (originalub19072k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19072k7 := memo originalub19072k7 eub19072k7 vub19072k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19200k7 : Cache ((collect FineGeometry.Nine.source 7 19200).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19200k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19200)) eb19200k7.val (endValue FineGeometry.Nine.source 7 19200)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19200k7 := input (q:=9) (k:=7) (t:=19200) (by decide) FineGeometry.Nine.source eb19200k7 vb19200k7 (by decide +kernel)
private noncomputable abbrev originalhb19200k7 := coarsen b19200k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19200k7 : Cache (originalhb19200k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19200k7 : Cache (originalhb19200k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19200k7 := memo originalhb19200k7 ehb19200k7 vhb19200k7
private noncomputable abbrev originalub19200k7 := coarsen hb19200k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19200k7 : Cache (originalub19200k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19200k7 : Cache (originalub19200k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19200k7 := memo originalub19200k7 eub19200k7 vub19200k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19328k7 : Cache ((collect FineGeometry.Nine.source 7 19328).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19328k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19328)) eb19328k7.val (endValue FineGeometry.Nine.source 7 19328)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19328k7 := input (q:=9) (k:=7) (t:=19328) (by decide) FineGeometry.Nine.source eb19328k7 vb19328k7 (by decide +kernel)
private noncomputable abbrev originalhb19328k7 := coarsen b19328k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19328k7 : Cache (originalhb19328k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19328k7 : Cache (originalhb19328k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19328k7 := memo originalhb19328k7 ehb19328k7 vhb19328k7
private noncomputable abbrev originalub19328k7 := coarsen hb19328k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19328k7 : Cache (originalub19328k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19328k7 : Cache (originalub19328k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19328k7 := memo originalub19328k7 eub19328k7 vub19328k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19456k7 : Cache ((collect FineGeometry.Nine.source 7 19456).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19456k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19456)) eb19456k7.val (endValue FineGeometry.Nine.source 7 19456)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19456k7 := input (q:=9) (k:=7) (t:=19456) (by decide) FineGeometry.Nine.source eb19456k7 vb19456k7 (by decide +kernel)
private noncomputable abbrev originalhb19456k7 := coarsen b19456k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19456k7 : Cache (originalhb19456k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19456k7 : Cache (originalhb19456k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19456k7 := memo originalhb19456k7 ehb19456k7 vhb19456k7
private noncomputable abbrev originalub19456k7 := coarsen hb19456k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19456k7 : Cache (originalub19456k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19456k7 : Cache (originalub19456k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19456k7 := memo originalub19456k7 eub19456k7 vub19456k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19584k7 : Cache ((collect FineGeometry.Nine.source 7 19584).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19584k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19584)) eb19584k7.val (endValue FineGeometry.Nine.source 7 19584)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19584k7 := input (q:=9) (k:=7) (t:=19584) (by decide) FineGeometry.Nine.source eb19584k7 vb19584k7 (by decide +kernel)
private noncomputable abbrev originalhb19584k7 := coarsen b19584k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19584k7 : Cache (originalhb19584k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19584k7 : Cache (originalhb19584k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19584k7 := memo originalhb19584k7 ehb19584k7 vhb19584k7
private noncomputable abbrev originalub19584k7 := coarsen hb19584k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19584k7 : Cache (originalub19584k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19584k7 : Cache (originalub19584k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19584k7 := memo originalub19584k7 eub19584k7 vub19584k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19712k7 : Cache ((collect FineGeometry.Nine.source 7 19712).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19712k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19712)) eb19712k7.val (endValue FineGeometry.Nine.source 7 19712)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19712k7 := input (q:=9) (k:=7) (t:=19712) (by decide) FineGeometry.Nine.source eb19712k7 vb19712k7 (by decide +kernel)
private noncomputable abbrev originalhb19712k7 := coarsen b19712k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19712k7 : Cache (originalhb19712k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19712k7 : Cache (originalhb19712k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19712k7 := memo originalhb19712k7 ehb19712k7 vhb19712k7
private noncomputable abbrev originalub19712k7 := coarsen hb19712k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19712k7 : Cache (originalub19712k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19712k7 : Cache (originalub19712k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19712k7 := memo originalub19712k7 eub19712k7 vub19712k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19840k7 : Cache ((collect FineGeometry.Nine.source 7 19840).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19840k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19840)) eb19840k7.val (endValue FineGeometry.Nine.source 7 19840)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19840k7 := input (q:=9) (k:=7) (t:=19840) (by decide) FineGeometry.Nine.source eb19840k7 vb19840k7 (by decide +kernel)
private noncomputable abbrev originalhb19840k7 := coarsen b19840k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19840k7 : Cache (originalhb19840k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19840k7 : Cache (originalhb19840k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19840k7 := memo originalhb19840k7 ehb19840k7 vhb19840k7
private noncomputable abbrev originalub19840k7 := coarsen hb19840k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19840k7 : Cache (originalub19840k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19840k7 : Cache (originalub19840k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19840k7 := memo originalub19840k7 eub19840k7 vub19840k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb19968k7 : Cache ((collect FineGeometry.Nine.source 7 19968).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb19968k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 19968)) eb19968k7.val (endValue FineGeometry.Nine.source 7 19968)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b19968k7 := input (q:=9) (k:=7) (t:=19968) (by decide) FineGeometry.Nine.source eb19968k7 vb19968k7 (by decide +kernel)
private noncomputable abbrev originalhb19968k7 := coarsen b19968k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb19968k7 : Cache (originalhb19968k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb19968k7 : Cache (originalhb19968k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb19968k7 := memo originalhb19968k7 ehb19968k7 vhb19968k7
private noncomputable abbrev originalub19968k7 := coarsen hb19968k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub19968k7 : Cache (originalub19968k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub19968k7 : Cache (originalub19968k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub19968k7 := memo originalub19968k7 eub19968k7 vub19968k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20096k7 : Cache ((collect FineGeometry.Nine.source 7 20096).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20096k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20096)) eb20096k7.val (endValue FineGeometry.Nine.source 7 20096)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20096k7 := input (q:=9) (k:=7) (t:=20096) (by decide) FineGeometry.Nine.source eb20096k7 vb20096k7 (by decide +kernel)
private noncomputable abbrev originalhb20096k7 := coarsen b20096k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20096k7 : Cache (originalhb20096k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20096k7 : Cache (originalhb20096k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20096k7 := memo originalhb20096k7 ehb20096k7 vhb20096k7
private noncomputable abbrev originalub20096k7 := coarsen hb20096k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20096k7 : Cache (originalub20096k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20096k7 : Cache (originalub20096k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20096k7 := memo originalub20096k7 eub20096k7 vub20096k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20224k7 : Cache ((collect FineGeometry.Nine.source 7 20224).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20224k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20224)) eb20224k7.val (endValue FineGeometry.Nine.source 7 20224)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20224k7 := input (q:=9) (k:=7) (t:=20224) (by decide) FineGeometry.Nine.source eb20224k7 vb20224k7 (by decide +kernel)
private noncomputable abbrev originalhb20224k7 := coarsen b20224k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20224k7 : Cache (originalhb20224k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20224k7 : Cache (originalhb20224k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20224k7 := memo originalhb20224k7 ehb20224k7 vhb20224k7
private noncomputable abbrev originalub20224k7 := coarsen hb20224k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20224k7 : Cache (originalub20224k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20224k7 : Cache (originalub20224k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20224k7 := memo originalub20224k7 eub20224k7 vub20224k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20352k7 : Cache ((collect FineGeometry.Nine.source 7 20352).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20352k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20352)) eb20352k7.val (endValue FineGeometry.Nine.source 7 20352)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20352k7 := input (q:=9) (k:=7) (t:=20352) (by decide) FineGeometry.Nine.source eb20352k7 vb20352k7 (by decide +kernel)
private noncomputable abbrev originalhb20352k7 := coarsen b20352k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20352k7 : Cache (originalhb20352k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20352k7 : Cache (originalhb20352k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20352k7 := memo originalhb20352k7 ehb20352k7 vhb20352k7
private noncomputable abbrev originalub20352k7 := coarsen hb20352k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20352k7 : Cache (originalub20352k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20352k7 : Cache (originalub20352k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20352k7 := memo originalub20352k7 eub20352k7 vub20352k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20480k7 : Cache ((collect FineGeometry.Nine.source 7 20480).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20480k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20480)) eb20480k7.val (endValue FineGeometry.Nine.source 7 20480)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20480k7 := input (q:=9) (k:=7) (t:=20480) (by decide) FineGeometry.Nine.source eb20480k7 vb20480k7 (by decide +kernel)
private noncomputable abbrev originalhb20480k7 := coarsen b20480k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20480k7 : Cache (originalhb20480k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20480k7 : Cache (originalhb20480k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20480k7 := memo originalhb20480k7 ehb20480k7 vhb20480k7
private noncomputable abbrev originalub20480k7 := coarsen hb20480k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20480k7 : Cache (originalub20480k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20480k7 : Cache (originalub20480k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20480k7 := memo originalub20480k7 eub20480k7 vub20480k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20608k7 : Cache ((collect FineGeometry.Nine.source 7 20608).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20608k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20608)) eb20608k7.val (endValue FineGeometry.Nine.source 7 20608)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20608k7 := input (q:=9) (k:=7) (t:=20608) (by decide) FineGeometry.Nine.source eb20608k7 vb20608k7 (by decide +kernel)
private noncomputable abbrev originalhb20608k7 := coarsen b20608k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20608k7 : Cache (originalhb20608k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20608k7 : Cache (originalhb20608k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20608k7 := memo originalhb20608k7 ehb20608k7 vhb20608k7
private noncomputable abbrev originalub20608k7 := coarsen hb20608k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20608k7 : Cache (originalub20608k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20608k7 : Cache (originalub20608k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20608k7 := memo originalub20608k7 eub20608k7 vub20608k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20736k7 : Cache ((collect FineGeometry.Nine.source 7 20736).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20736k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20736)) eb20736k7.val (endValue FineGeometry.Nine.source 7 20736)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20736k7 := input (q:=9) (k:=7) (t:=20736) (by decide) FineGeometry.Nine.source eb20736k7 vb20736k7 (by decide +kernel)
private noncomputable abbrev originalhb20736k7 := coarsen b20736k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20736k7 : Cache (originalhb20736k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20736k7 : Cache (originalhb20736k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20736k7 := memo originalhb20736k7 ehb20736k7 vhb20736k7
private noncomputable abbrev originalub20736k7 := coarsen hb20736k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20736k7 : Cache (originalub20736k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20736k7 : Cache (originalub20736k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20736k7 := memo originalub20736k7 eub20736k7 vub20736k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20864k7 : Cache ((collect FineGeometry.Nine.source 7 20864).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20864k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20864)) eb20864k7.val (endValue FineGeometry.Nine.source 7 20864)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20864k7 := input (q:=9) (k:=7) (t:=20864) (by decide) FineGeometry.Nine.source eb20864k7 vb20864k7 (by decide +kernel)
private noncomputable abbrev originalhb20864k7 := coarsen b20864k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20864k7 : Cache (originalhb20864k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20864k7 : Cache (originalhb20864k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20864k7 := memo originalhb20864k7 ehb20864k7 vhb20864k7
private noncomputable abbrev originalub20864k7 := coarsen hb20864k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20864k7 : Cache (originalub20864k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20864k7 : Cache (originalub20864k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20864k7 := memo originalub20864k7 eub20864k7 vub20864k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb20992k7 : Cache ((collect FineGeometry.Nine.source 7 20992).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb20992k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 20992)) eb20992k7.val (endValue FineGeometry.Nine.source 7 20992)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b20992k7 := input (q:=9) (k:=7) (t:=20992) (by decide) FineGeometry.Nine.source eb20992k7 vb20992k7 (by decide +kernel)
private noncomputable abbrev originalhb20992k7 := coarsen b20992k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb20992k7 : Cache (originalhb20992k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb20992k7 : Cache (originalhb20992k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb20992k7 := memo originalhb20992k7 ehb20992k7 vhb20992k7
private noncomputable abbrev originalub20992k7 := coarsen hb20992k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub20992k7 : Cache (originalub20992k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub20992k7 : Cache (originalub20992k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub20992k7 := memo originalub20992k7 eub20992k7 vub20992k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb21120k7 : Cache ((collect FineGeometry.Nine.source 7 21120).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb21120k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 21120)) eb21120k7.val (endValue FineGeometry.Nine.source 7 21120)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b21120k7 := input (q:=9) (k:=7) (t:=21120) (by decide) FineGeometry.Nine.source eb21120k7 vb21120k7 (by decide +kernel)
private noncomputable abbrev originalhb21120k7 := coarsen b21120k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb21120k7 : Cache (originalhb21120k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb21120k7 : Cache (originalhb21120k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb21120k7 := memo originalhb21120k7 ehb21120k7 vhb21120k7
private noncomputable abbrev originalub21120k7 := coarsen hb21120k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub21120k7 : Cache (originalub21120k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub21120k7 : Cache (originalub21120k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub21120k7 := memo originalub21120k7 eub21120k7 vub21120k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb21248k7 : Cache ((collect FineGeometry.Nine.source 7 21248).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb21248k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 21248)) eb21248k7.val (endValue FineGeometry.Nine.source 7 21248)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b21248k7 := input (q:=9) (k:=7) (t:=21248) (by decide) FineGeometry.Nine.source eb21248k7 vb21248k7 (by decide +kernel)
private noncomputable abbrev originalhb21248k7 := coarsen b21248k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb21248k7 : Cache (originalhb21248k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb21248k7 : Cache (originalhb21248k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb21248k7 := memo originalhb21248k7 ehb21248k7 vhb21248k7
private noncomputable abbrev originalub21248k7 := coarsen hb21248k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub21248k7 : Cache (originalub21248k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub21248k7 : Cache (originalub21248k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub21248k7 := memo originalub21248k7 eub21248k7 vub21248k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb21376k7 : Cache ((collect FineGeometry.Nine.source 7 21376).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb21376k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 21376)) eb21376k7.val (endValue FineGeometry.Nine.source 7 21376)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b21376k7 := input (q:=9) (k:=7) (t:=21376) (by decide) FineGeometry.Nine.source eb21376k7 vb21376k7 (by decide +kernel)
private noncomputable abbrev originalhb21376k7 := coarsen b21376k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb21376k7 : Cache (originalhb21376k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb21376k7 : Cache (originalhb21376k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb21376k7 := memo originalhb21376k7 ehb21376k7 vhb21376k7
private noncomputable abbrev originalub21376k7 := coarsen hb21376k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub21376k7 : Cache (originalub21376k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub21376k7 : Cache (originalub21376k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub21376k7 := memo originalub21376k7 eub21376k7 vub21376k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb21504k7 : Cache ((collect FineGeometry.Nine.source 7 21504).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb21504k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 21504)) eb21504k7.val (endValue FineGeometry.Nine.source 7 21504)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b21504k7 := input (q:=9) (k:=7) (t:=21504) (by decide) FineGeometry.Nine.source eb21504k7 vb21504k7 (by decide +kernel)
private noncomputable abbrev originalhb21504k7 := coarsen b21504k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb21504k7 : Cache (originalhb21504k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb21504k7 : Cache (originalhb21504k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb21504k7 := memo originalhb21504k7 ehb21504k7 vhb21504k7
private noncomputable abbrev originalub21504k7 := coarsen hb21504k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub21504k7 : Cache (originalub21504k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub21504k7 : Cache (originalub21504k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub21504k7 := memo originalub21504k7 eub21504k7 vub21504k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb21632k7 : Cache ((collect FineGeometry.Nine.source 7 21632).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb21632k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 21632)) eb21632k7.val (endValue FineGeometry.Nine.source 7 21632)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b21632k7 := input (q:=9) (k:=7) (t:=21632) (by decide) FineGeometry.Nine.source eb21632k7 vb21632k7 (by decide +kernel)
private noncomputable abbrev originalhb21632k7 := coarsen b21632k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb21632k7 : Cache (originalhb21632k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb21632k7 : Cache (originalhb21632k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb21632k7 := memo originalhb21632k7 ehb21632k7 vhb21632k7
private noncomputable abbrev originalub21632k7 := coarsen hb21632k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub21632k7 : Cache (originalub21632k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub21632k7 : Cache (originalub21632k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub21632k7 := memo originalub21632k7 eub21632k7 vub21632k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb21760k7 : Cache ((collect FineGeometry.Nine.source 7 21760).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb21760k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 21760)) eb21760k7.val (endValue FineGeometry.Nine.source 7 21760)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b21760k7 := input (q:=9) (k:=7) (t:=21760) (by decide) FineGeometry.Nine.source eb21760k7 vb21760k7 (by decide +kernel)
private noncomputable abbrev originalhb21760k7 := coarsen b21760k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb21760k7 : Cache (originalhb21760k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb21760k7 : Cache (originalhb21760k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb21760k7 := memo originalhb21760k7 ehb21760k7 vhb21760k7
private noncomputable abbrev originalub21760k7 := coarsen hb21760k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub21760k7 : Cache (originalub21760k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub21760k7 : Cache (originalub21760k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub21760k7 := memo originalub21760k7 eub21760k7 vub21760k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb21888k7 : Cache ((collect FineGeometry.Nine.source 7 21888).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb21888k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 21888)) eb21888k7.val (endValue FineGeometry.Nine.source 7 21888)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b21888k7 := input (q:=9) (k:=7) (t:=21888) (by decide) FineGeometry.Nine.source eb21888k7 vb21888k7 (by decide +kernel)
private noncomputable abbrev originalhb21888k7 := coarsen b21888k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb21888k7 : Cache (originalhb21888k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb21888k7 : Cache (originalhb21888k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb21888k7 := memo originalhb21888k7 ehb21888k7 vhb21888k7
private noncomputable abbrev originalub21888k7 := coarsen hb21888k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub21888k7 : Cache (originalub21888k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub21888k7 : Cache (originalub21888k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub21888k7 := memo originalub21888k7 eub21888k7 vub21888k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22016k7 : Cache ((collect FineGeometry.Nine.source 7 22016).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22016k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22016)) eb22016k7.val (endValue FineGeometry.Nine.source 7 22016)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22016k7 := input (q:=9) (k:=7) (t:=22016) (by decide) FineGeometry.Nine.source eb22016k7 vb22016k7 (by decide +kernel)
private noncomputable abbrev originalhb22016k7 := coarsen b22016k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22016k7 : Cache (originalhb22016k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22016k7 : Cache (originalhb22016k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22016k7 := memo originalhb22016k7 ehb22016k7 vhb22016k7
private noncomputable abbrev originalub22016k7 := coarsen hb22016k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22016k7 : Cache (originalub22016k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22016k7 : Cache (originalub22016k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22016k7 := memo originalub22016k7 eub22016k7 vub22016k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22144k7 : Cache ((collect FineGeometry.Nine.source 7 22144).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22144k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22144)) eb22144k7.val (endValue FineGeometry.Nine.source 7 22144)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22144k7 := input (q:=9) (k:=7) (t:=22144) (by decide) FineGeometry.Nine.source eb22144k7 vb22144k7 (by decide +kernel)
private noncomputable abbrev originalhb22144k7 := coarsen b22144k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22144k7 : Cache (originalhb22144k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22144k7 : Cache (originalhb22144k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22144k7 := memo originalhb22144k7 ehb22144k7 vhb22144k7
private noncomputable abbrev originalub22144k7 := coarsen hb22144k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22144k7 : Cache (originalub22144k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22144k7 : Cache (originalub22144k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22144k7 := memo originalub22144k7 eub22144k7 vub22144k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eb22272k7 : Cache ((collect FineGeometry.Nine.source 7 22272).2) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vb22272k7 : Cache (flagWord (8+7) (wordWidth 9 (endValue FineGeometry.Nine.source 7 22272)) eb22272k7.val (endValue FineGeometry.Nine.source 7 22272)) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
noncomputable def b22272k7 := input (q:=9) (k:=7) (t:=22272) (by decide) FineGeometry.Nine.source eb22272k7 vb22272k7 (by decide +kernel)
private noncomputable abbrev originalhb22272k7 := coarsen b22272k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def ehb22272k7 : Cache (originalhb22272k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vhb22272k7 : Cache (originalhb22272k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def hb22272k7 := memo originalhb22272k7 ehb22272k7 vhb22272k7
private noncomputable abbrev originalub22272k7 := coarsen hb22272k7
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def eub22272k7 : Cache (originalub22272k7.edges) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
set_option maxRecDepth 32768 in
set_option maxHeartbeats 0 in
private noncomputable def vub22272k7 : Cache (originalub22272k7.data) := by
  refine ⟨?v,?c⟩
  case c => reduce; rfl
noncomputable def ub22272k7 := memo originalub22272k7 eub22272k7 vub22272k7
end PrimePowerAP.CommonBands
