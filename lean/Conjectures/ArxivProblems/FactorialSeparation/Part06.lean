import Conjectures.ArxivProblems.FactorialSeparation.Part05

namespace FactorialSeparation
open Real Finset
open Finset Real

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1555 : thetaBlock 0 0 1555 = 277900 :=
  thetaBlock_increment prefix0_1549 ((thetaFold_eq 0 1549 6).symm.trans thetaStep0_1549) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1554 : (∑ i ∈ Nat.primesLE 1554, approxBitsLo i) = 277900 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1554).trans prefix0_1555
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1555 : thetaFold 0 1555 27 = 5430 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1582 : thetaBlock 0 0 1582 = 283330 :=
  thetaBlock_increment prefix0_1555 ((thetaFold_eq 0 1555 27).symm.trans thetaStep0_1555) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1581 : (∑ i ∈ Nat.primesLE 1581, approxBitsLo i) = 283330 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1581).trans prefix0_1582
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1582 : thetaFold 0 1582 5 = 1359 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1587 : thetaBlock 0 0 1587 = 284689 :=
  thetaBlock_increment prefix0_1582 ((thetaFold_eq 0 1582 5).symm.trans thetaStep0_1582) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1586 : (∑ i ∈ Nat.primesLE 1586, approxBitsLo i) = 284689 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1586).trans prefix0_1587
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1587 : thetaFold 0 1587 5 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1592 : thetaBlock 0 0 1592 = 284689 :=
  thetaBlock_increment prefix0_1587 ((thetaFold_eq 0 1587 5).symm.trans thetaStep0_1587) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1591 : (∑ i ∈ Nat.primesLE 1591, approxBitsLo i) = 284689 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1591).trans prefix0_1592
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1592 : thetaFold 0 1592 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1596 : thetaBlock 0 0 1596 = 284689 :=
  thetaBlock_increment prefix0_1592 ((thetaFold_eq 0 1592 4).symm.trans thetaStep0_1592) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1595 : (∑ i ∈ Nat.primesLE 1595, approxBitsLo i) = 284689 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1595).trans prefix0_1596
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1596 : thetaFold 0 1596 22 = 6811 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1618 : thetaBlock 0 0 1618 = 291500 :=
  thetaBlock_increment prefix0_1596 ((thetaFold_eq 0 1596 22).symm.trans thetaStep0_1596) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1617 : (∑ i ∈ Nat.primesLE 1617, approxBitsLo i) = 291500 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1617).trans prefix0_1618
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1618 : thetaFold 0 1618 5 = 2728 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1623 : thetaBlock 0 0 1623 = 294228 :=
  thetaBlock_increment prefix0_1618 ((thetaFold_eq 0 1618 5).symm.trans thetaStep0_1618) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1622 : (∑ i ∈ Nat.primesLE 1622, approxBitsLo i) = 294228 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1622).trans prefix0_1623
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1623 : thetaFold 0 1623 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1627 : thetaBlock 0 0 1627 = 294228 :=
  thetaBlock_increment prefix0_1623 ((thetaFold_eq 0 1623 4).symm.trans thetaStep0_1623) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1626 : (∑ i ∈ Nat.primesLE 1626, approxBitsLo i) = 294228 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1626).trans prefix0_1627
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1627 : thetaFold 0 1627 12 = 2731 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1639 : thetaBlock 0 0 1639 = 296959 :=
  thetaBlock_increment prefix0_1627 ((thetaFold_eq 0 1627 12).symm.trans thetaStep0_1627) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1638 : (∑ i ∈ Nat.primesLE 1638, approxBitsLo i) = 296959 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1638).trans prefix0_1639
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1639 : thetaFold 0 1639 7 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1646 : thetaBlock 0 0 1646 = 296959 :=
  thetaBlock_increment prefix0_1639 ((thetaFold_eq 0 1639 7).symm.trans thetaStep0_1639) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1645 : (∑ i ∈ Nat.primesLE 1645, approxBitsLo i) = 296959 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1645).trans prefix0_1646
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1646 : thetaFold 0 1646 20 = 2736 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1666 : thetaBlock 0 0 1666 = 299695 :=
  thetaBlock_increment prefix0_1646 ((thetaFold_eq 0 1646 20).symm.trans thetaStep0_1646) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1665 : (∑ i ∈ Nat.primesLE 1665, approxBitsLo i) = 299695 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1665).trans prefix0_1666
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1666 : thetaFold 0 1666 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1667 : thetaBlock 0 0 1667 = 299695 :=
  thetaBlock_increment prefix0_1666 ((thetaFold_eq 0 1666 1).symm.trans thetaStep0_1666) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1666 : (∑ i ∈ Nat.primesLE 1666, approxBitsLo i) = 299695 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1666).trans prefix0_1667
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1667 : thetaFold 0 1667 32 = 5483 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1699 : thetaBlock 0 0 1699 = 305178 :=
  thetaBlock_increment prefix0_1667 ((thetaFold_eq 0 1667 32).symm.trans thetaStep0_1667) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1698 : (∑ i ∈ Nat.primesLE 1698, approxBitsLo i) = 305178 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1698).trans prefix0_1699
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1699 : thetaFold 0 1699 8 = 1373 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1707 : thetaBlock 0 0 1707 = 306551 :=
  thetaBlock_increment prefix0_1699 ((thetaFold_eq 0 1699 8).symm.trans thetaStep0_1699) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1706 : (∑ i ∈ Nat.primesLE 1706, approxBitsLo i) = 306551 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1706).trans prefix0_1707
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1707 : thetaFold 0 1707 4 = 1374 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1711 : thetaBlock 0 0 1711 = 307925 :=
  thetaBlock_increment prefix0_1707 ((thetaFold_eq 0 1707 4).symm.trans thetaStep0_1707) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1710 : (∑ i ∈ Nat.primesLE 1710, approxBitsLo i) = 307925 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1710).trans prefix0_1711
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1711 : thetaFold 0 1711 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1713 : thetaBlock 0 0 1713 = 307925 :=
  thetaBlock_increment prefix0_1711 ((thetaFold_eq 0 1711 2).symm.trans thetaStep0_1711) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1712 : (∑ i ∈ Nat.primesLE 1712, approxBitsLo i) = 307925 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1712).trans prefix0_1713
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1713 : thetaFold 0 1713 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1716 : thetaBlock 0 0 1716 = 307925 :=
  thetaBlock_increment prefix0_1713 ((thetaFold_eq 0 1713 3).symm.trans thetaStep0_1713) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1715 : (∑ i ∈ Nat.primesLE 1715, approxBitsLo i) = 307925 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1715).trans prefix0_1716
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1716 : thetaFold 0 1716 6 = 1375 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1722 : thetaBlock 0 0 1722 = 309300 :=
  thetaBlock_increment prefix0_1716 ((thetaFold_eq 0 1716 6).symm.trans thetaStep0_1716) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1721 : (∑ i ∈ Nat.primesLE 1721, approxBitsLo i) = 309300 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1721).trans prefix0_1722
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1722 : thetaFold 0 1722 17 = 2751 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1739 : thetaBlock 0 0 1739 = 312051 :=
  thetaBlock_increment prefix0_1722 ((thetaFold_eq 0 1722 17).symm.trans thetaStep0_1722) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1738 : (∑ i ∈ Nat.primesLE 1738, approxBitsLo i) = 312051 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1738).trans prefix0_1739
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1739 : thetaFold 0 1739 12 = 2755 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1751 : thetaBlock 0 0 1751 = 314806 :=
  thetaBlock_increment prefix0_1739 ((thetaFold_eq 0 1739 12).symm.trans thetaStep0_1739) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1750 : (∑ i ∈ Nat.primesLE 1750, approxBitsLo i) = 314806 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1750).trans prefix0_1751
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1751 : thetaFold 0 1751 10 = 2758 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1761 : thetaBlock 0 0 1761 = 317564 :=
  thetaBlock_increment prefix0_1751 ((thetaFold_eq 0 1751 10).symm.trans thetaStep0_1751) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1760 : (∑ i ∈ Nat.primesLE 1760, approxBitsLo i) = 317564 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1760).trans prefix0_1761
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1761 : thetaFold 0 1761 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1765 : thetaBlock 0 0 1765 = 317564 :=
  thetaBlock_increment prefix0_1761 ((thetaFold_eq 0 1761 4).symm.trans thetaStep0_1761) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1764 : (∑ i ∈ Nat.primesLE 1764, approxBitsLo i) = 317564 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1764).trans prefix0_1765
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1765 : thetaFold 0 1765 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1769 : thetaBlock 0 0 1769 = 317564 :=
  thetaBlock_increment prefix0_1765 ((thetaFold_eq 0 1765 4).symm.trans thetaStep0_1765) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1768 : (∑ i ∈ Nat.primesLE 1768, approxBitsLo i) = 317564 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1768).trans prefix0_1769
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1769 : thetaFold 0 1769 9 = 1381 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1778 : thetaBlock 0 0 1778 = 318945 :=
  thetaBlock_increment prefix0_1769 ((thetaFold_eq 0 1769 9).symm.trans thetaStep0_1769) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1777 : (∑ i ∈ Nat.primesLE 1777, approxBitsLo i) = 318945 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1777).trans prefix0_1778
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1778 : thetaFold 0 1778 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1781 : thetaBlock 0 0 1781 = 318945 :=
  thetaBlock_increment prefix0_1778 ((thetaFold_eq 0 1778 3).symm.trans thetaStep0_1778) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1780 : (∑ i ∈ Nat.primesLE 1780, approxBitsLo i) = 318945 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1780).trans prefix0_1781
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1781 : thetaFold 0 1781 11 = 4145 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1792 : thetaBlock 0 0 1792 = 323090 :=
  thetaBlock_increment prefix0_1781 ((thetaFold_eq 0 1781 11).symm.trans thetaStep0_1781) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1791 : (∑ i ∈ Nat.primesLE 1791, approxBitsLo i) = 323090 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1791).trans prefix0_1792
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1792 : thetaFold 0 1792 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1793 : thetaBlock 0 0 1793 = 323090 :=
  thetaBlock_increment prefix0_1792 ((thetaFold_eq 0 1792 1).symm.trans thetaStep0_1792) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1792 : (∑ i ∈ Nat.primesLE 1792, approxBitsLo i) = 323090 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1792).trans prefix0_1793
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1793 : thetaFold 0 1793 11 = 1384 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1804 : thetaBlock 0 0 1804 = 324474 :=
  thetaBlock_increment prefix0_1793 ((thetaFold_eq 0 1793 11).symm.trans thetaStep0_1793) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1803 : (∑ i ∈ Nat.primesLE 1803, approxBitsLo i) = 324474 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1803).trans prefix0_1804
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1804 : thetaFold 0 1804 20 = 2769 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1824 : thetaBlock 0 0 1824 = 327243 :=
  thetaBlock_increment prefix0_1804 ((thetaFold_eq 0 1804 20).symm.trans thetaStep0_1804) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1823 : (∑ i ∈ Nat.primesLE 1823, approxBitsLo i) = 327243 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1823).trans prefix0_1824
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1824 : thetaFold 0 1824 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1828 : thetaBlock 0 0 1828 = 327243 :=
  thetaBlock_increment prefix0_1824 ((thetaFold_eq 0 1824 4).symm.trans thetaStep0_1824) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1827 : (∑ i ∈ Nat.primesLE 1827, approxBitsLo i) = 327243 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1827).trans prefix0_1828
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1828 : thetaFold 0 1828 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1831 : thetaBlock 0 0 1831 = 327243 :=
  thetaBlock_increment prefix0_1828 ((thetaFold_eq 0 1828 3).symm.trans thetaStep0_1828) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1830 : (∑ i ∈ Nat.primesLE 1830, approxBitsLo i) = 327243 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1830).trans prefix0_1831
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1831 : thetaFold 0 1831 9 = 1386 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1840 : thetaBlock 0 0 1840 = 328629 :=
  thetaBlock_increment prefix0_1831 ((thetaFold_eq 0 1831 9).symm.trans thetaStep0_1831) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1839 : (∑ i ∈ Nat.primesLE 1839, approxBitsLo i) = 328629 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1839).trans prefix0_1840
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1840 : thetaFold 0 1840 4 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1844 : thetaBlock 0 0 1844 = 328629 :=
  thetaBlock_increment prefix0_1840 ((thetaFold_eq 0 1840 4).symm.trans thetaStep0_1840) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1843 : (∑ i ∈ Nat.primesLE 1843, approxBitsLo i) = 328629 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1843).trans prefix0_1844
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1844 : thetaFold 0 1844 27 = 4167 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1871 : thetaBlock 0 0 1871 = 332796 :=
  thetaBlock_increment prefix0_1844 ((thetaFold_eq 0 1844 27).symm.trans thetaStep0_1844) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1870 : (∑ i ∈ Nat.primesLE 1870, approxBitsLo i) = 332796 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1870).trans prefix0_1871
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1871 : thetaFold 0 1871 16 = 5563 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1887 : thetaBlock 0 0 1887 = 338359 :=
  thetaBlock_increment prefix0_1871 ((thetaFold_eq 0 1871 16).symm.trans thetaStep0_1871) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1886 : (∑ i ∈ Nat.primesLE 1886, approxBitsLo i) = 338359 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1886).trans prefix0_1887
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1887 : thetaFold 0 1887 3 = 1392 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1890 : thetaBlock 0 0 1890 = 339751 :=
  thetaBlock_increment prefix0_1887 ((thetaFold_eq 0 1887 3).symm.trans thetaStep0_1887) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1889 : (∑ i ∈ Nat.primesLE 1889, approxBitsLo i) = 339751 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1889).trans prefix0_1890
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1890 : thetaFold 0 1890 12 = 1393 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1902 : thetaBlock 0 0 1902 = 341144 :=
  thetaBlock_increment prefix0_1890 ((thetaFold_eq 0 1890 12).symm.trans thetaStep0_1890) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1901 : (∑ i ∈ Nat.primesLE 1901, approxBitsLo i) = 341144 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1901).trans prefix0_1902
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1902 : thetaFold 0 1902 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1905 : thetaBlock 0 0 1905 = 341144 :=
  thetaBlock_increment prefix0_1902 ((thetaFold_eq 0 1902 3).symm.trans thetaStep0_1902) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1904 : (∑ i ∈ Nat.primesLE 1904, approxBitsLo i) = 341144 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1904).trans prefix0_1905
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1905 : thetaFold 0 1905 11 = 2789 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1916 : thetaBlock 0 0 1916 = 343933 :=
  thetaBlock_increment prefix0_1905 ((thetaFold_eq 0 1905 11).symm.trans thetaStep0_1905) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1915 : (∑ i ∈ Nat.primesLE 1915, approxBitsLo i) = 343933 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1915).trans prefix0_1916
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1916 : thetaFold 0 1916 6 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1922 : thetaBlock 0 0 1922 = 343933 :=
  thetaBlock_increment prefix0_1916 ((thetaFold_eq 0 1916 6).symm.trans thetaStep0_1916) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1921 : (∑ i ∈ Nat.primesLE 1921, approxBitsLo i) = 343933 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1921).trans prefix0_1922
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1922 : thetaFold 0 1922 10 = 1396 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1932 : thetaBlock 0 0 1932 = 345329 :=
  thetaBlock_increment prefix0_1922 ((thetaFold_eq 0 1922 10).symm.trans thetaStep0_1922) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1931 : (∑ i ∈ Nat.primesLE 1931, approxBitsLo i) = 345329 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1931).trans prefix0_1932
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1932 : thetaFold 0 1932 4 = 1396 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1936 : thetaBlock 0 0 1936 = 346725 :=
  thetaBlock_increment prefix0_1932 ((thetaFold_eq 0 1932 4).symm.trans thetaStep0_1932) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1935 : (∑ i ∈ Nat.primesLE 1935, approxBitsLo i) = 346725 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1935).trans prefix0_1936
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1936 : thetaFold 0 1936 19 = 2796 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1955 : thetaBlock 0 0 1955 = 349521 :=
  thetaBlock_increment prefix0_1936 ((thetaFold_eq 0 1936 19).symm.trans thetaStep0_1936) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1954 : (∑ i ∈ Nat.primesLE 1954, approxBitsLo i) = 349521 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1954).trans prefix0_1955
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1955 : thetaFold 0 1955 20 = 1400 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1975 : thetaBlock 0 0 1975 = 350921 :=
  thetaBlock_increment prefix0_1955 ((thetaFold_eq 0 1955 20).symm.trans thetaStep0_1955) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1974 : (∑ i ∈ Nat.primesLE 1974, approxBitsLo i) = 350921 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1974).trans prefix0_1975
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1975 : thetaFold 0 1975 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1977 : thetaBlock 0 0 1977 = 350921 :=
  thetaBlock_increment prefix0_1975 ((thetaFold_eq 0 1975 2).symm.trans thetaStep0_1975) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1976 : (∑ i ∈ Nat.primesLE 1976, approxBitsLo i) = 350921 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1976).trans prefix0_1977
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1977 : thetaFold 0 1977 13 = 2803 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_1990 : thetaBlock 0 0 1990 = 353724 :=
  thetaBlock_increment prefix0_1977 ((thetaFold_eq 0 1977 13).symm.trans thetaStep0_1977) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_1989 : (∑ i ∈ Nat.primesLE 1989, approxBitsLo i) = 353724 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 1989).trans prefix0_1990
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_1990 : thetaFold 0 1990 12 = 4206 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2002 : thetaBlock 0 0 2002 = 357930 :=
  thetaBlock_increment prefix0_1990 ((thetaFold_eq 0 1990 12).symm.trans thetaStep0_1990) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2001 : (∑ i ∈ Nat.primesLE 2001, approxBitsLo i) = 357930 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2001).trans prefix0_2002
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2002 : thetaFold 0 2002 5 = 1403 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2007 : thetaBlock 0 0 2007 = 359333 :=
  thetaBlock_increment prefix0_2002 ((thetaFold_eq 0 2002 5).symm.trans thetaStep0_2002) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2006 : (∑ i ∈ Nat.primesLE 2006, approxBitsLo i) = 359333 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2006).trans prefix0_2007
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2007 : thetaFold 0 2007 20 = 2809 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2027 : thetaBlock 0 0 2027 = 362142 :=
  thetaBlock_increment prefix0_2007 ((thetaFold_eq 0 2007 20).symm.trans thetaStep0_2007) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2026 : (∑ i ∈ Nat.primesLE 2026, approxBitsLo i) = 362142 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2026).trans prefix0_2027
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2027 : thetaFold 0 2027 1 = 1405 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2028 : thetaBlock 0 0 2028 = 363547 :=
  thetaBlock_increment prefix0_2027 ((thetaFold_eq 0 2027 1).symm.trans thetaStep0_2027) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2027 : (∑ i ∈ Nat.primesLE 2027, approxBitsLo i) = 363547 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2027).trans prefix0_2028
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2028 : thetaFold 0 2028 27 = 4219 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2055 : thetaBlock 0 0 2055 = 367766 :=
  thetaBlock_increment prefix0_2028 ((thetaFold_eq 0 2028 27).symm.trans thetaStep0_2028) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2054 : (∑ i ∈ Nat.primesLE 2054, approxBitsLo i) = 367766 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2054).trans prefix0_2055
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2055 : thetaFold 0 2055 28 = 4227 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2083 : thetaBlock 0 0 2083 = 371993 :=
  thetaBlock_increment prefix0_2055 ((thetaFold_eq 0 2055 28).symm.trans thetaStep0_2055) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2082 : (∑ i ∈ Nat.primesLE 2082, approxBitsLo i) = 371993 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2082).trans prefix0_2083
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2083 : thetaFold 0 2083 24 = 5642 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2107 : thetaBlock 0 0 2107 = 377635 :=
  thetaBlock_increment prefix0_2083 ((thetaFold_eq 0 2083 24).symm.trans thetaStep0_2083) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2106 : (∑ i ∈ Nat.primesLE 2106, approxBitsLo i) = 377635 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2106).trans prefix0_2107
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2107 : thetaFold 0 2107 20 = 2825 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2127 : thetaBlock 0 0 2127 = 380460 :=
  thetaBlock_increment prefix0_2107 ((thetaFold_eq 0 2107 20).symm.trans thetaStep0_2107) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2126 : (∑ i ∈ Nat.primesLE 2126, approxBitsLo i) = 380460 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2126).trans prefix0_2127
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2127 : thetaFold 0 2127 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2128 : thetaBlock 0 0 2128 = 380460 :=
  thetaBlock_increment prefix0_2127 ((thetaFold_eq 0 2127 1).symm.trans thetaStep0_2127) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2127 : (∑ i ∈ Nat.primesLE 2127, approxBitsLo i) = 380460 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2127).trans prefix0_2128
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2128 : thetaFold 0 2128 1 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2129 : thetaBlock 0 0 2129 = 380460 :=
  thetaBlock_increment prefix0_2128 ((thetaFold_eq 0 2128 1).symm.trans thetaStep0_2128) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2128 : (∑ i ∈ Nat.primesLE 2128, approxBitsLo i) = 380460 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2128).trans prefix0_2129
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2129 : thetaFold 0 2129 8 = 2830 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2137 : thetaBlock 0 0 2137 = 383290 :=
  thetaBlock_increment prefix0_2129 ((thetaFold_eq 0 2129 8).symm.trans thetaStep0_2129) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2136 : (∑ i ∈ Nat.primesLE 2136, approxBitsLo i) = 383290 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2136).trans prefix0_2137
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2137 : thetaFold 0 2137 14 = 4245 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2151 : thetaBlock 0 0 2151 = 387535 :=
  thetaBlock_increment prefix0_2137 ((thetaFold_eq 0 2137 14).symm.trans thetaStep0_2137) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2150 : (∑ i ∈ Nat.primesLE 2150, approxBitsLo i) = 387535 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2150).trans prefix0_2151
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2151 : thetaFold 0 2151 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2153 : thetaBlock 0 0 2153 = 387535 :=
  thetaBlock_increment prefix0_2151 ((thetaFold_eq 0 2151 2).symm.trans thetaStep0_2151) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2152 : (∑ i ∈ Nat.primesLE 2152, approxBitsLo i) = 387535 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2152).trans prefix0_2153
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2153 : thetaFold 0 2153 20 = 2833 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2173 : thetaBlock 0 0 2173 = 390368 :=
  thetaBlock_increment prefix0_2153 ((thetaFold_eq 0 2153 20).symm.trans thetaStep0_2153) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2172 : (∑ i ∈ Nat.primesLE 2172, approxBitsLo i) = 390368 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2172).trans prefix0_2173
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2173 : thetaFold 0 2173 33 = 2839 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2206 : thetaBlock 0 0 2206 = 393207 :=
  thetaBlock_increment prefix0_2173 ((thetaFold_eq 0 2173 33).symm.trans thetaStep0_2173) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2205 : (∑ i ∈ Nat.primesLE 2205, approxBitsLo i) = 393207 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2205).trans prefix0_2206
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2206 : thetaFold 0 2206 16 = 4262 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2222 : thetaBlock 0 0 2222 = 397469 :=
  thetaBlock_increment prefix0_2206 ((thetaFold_eq 0 2206 16).symm.trans thetaStep0_2206) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2221 : (∑ i ∈ Nat.primesLE 2221, approxBitsLo i) = 397469 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2221).trans prefix0_2222
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2222 : thetaFold 0 2222 43 = 5694 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2265 : thetaBlock 0 0 2265 = 403163 :=
  thetaBlock_increment prefix0_2222 ((thetaFold_eq 0 2222 43).symm.trans thetaStep0_2222) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2264 : (∑ i ∈ Nat.primesLE 2264, approxBitsLo i) = 403163 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2264).trans prefix0_2265
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2265 : thetaFold 0 2265 10 = 4277 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2275 : thetaBlock 0 0 2275 = 407440 :=
  thetaBlock_increment prefix0_2265 ((thetaFold_eq 0 2265 10).symm.trans thetaStep0_2265) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2274 : (∑ i ∈ Nat.primesLE 2274, approxBitsLo i) = 407440 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2274).trans prefix0_2275
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2275 : thetaFold 0 2275 6 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2281 : thetaBlock 0 0 2281 = 407440 :=
  thetaBlock_increment prefix0_2275 ((thetaFold_eq 0 2275 6).symm.trans thetaStep0_2275) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2280 : (∑ i ∈ Nat.primesLE 2280, approxBitsLo i) = 407440 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2280).trans prefix0_2281
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2281 : thetaFold 0 2281 19 = 5710 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2300 : thetaBlock 0 0 2300 = 413150 :=
  thetaBlock_increment prefix0_2281 ((thetaFold_eq 0 2281 19).symm.trans thetaStep0_2281) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2299 : (∑ i ∈ Nat.primesLE 2299, approxBitsLo i) = 413150 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2299).trans prefix0_2300
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2300 : thetaFold 0 2300 2 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2302 : thetaBlock 0 0 2302 = 413150 :=
  thetaBlock_increment prefix0_2300 ((thetaFold_eq 0 2300 2).symm.trans thetaStep0_2300) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2301 : (∑ i ∈ Nat.primesLE 2301, approxBitsLo i) = 413150 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2301).trans prefix0_2302
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2302 : thetaFold 0 2302 32 = 4289 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2334 : thetaBlock 0 0 2334 = 417439 :=
  thetaBlock_increment prefix0_2302 ((thetaFold_eq 0 2302 32).symm.trans thetaStep0_2302) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2333 : (∑ i ∈ Nat.primesLE 2333, approxBitsLo i) = 417439 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2333).trans prefix0_2334
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2334 : thetaFold 0 2334 14 = 4296 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2348 : thetaBlock 0 0 2348 = 421735 :=
  thetaBlock_increment prefix0_2334 ((thetaFold_eq 0 2334 14).symm.trans thetaStep0_2334) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2347 : (∑ i ∈ Nat.primesLE 2347, approxBitsLo i) = 421735 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2347).trans prefix0_2348
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2348 : thetaFold 0 2348 16 = 2865 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2364 : thetaBlock 0 0 2364 = 424600 :=
  thetaBlock_increment prefix0_2348 ((thetaFold_eq 0 2348 16).symm.trans thetaStep0_2348) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2363 : (∑ i ∈ Nat.primesLE 2363, approxBitsLo i) = 424600 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2363).trans prefix0_2364
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2364 : thetaFold 0 2364 10 = 1434 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2374 : thetaBlock 0 0 2374 = 426034 :=
  thetaBlock_increment prefix0_2364 ((thetaFold_eq 0 2364 10).symm.trans thetaStep0_2364) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2373 : (∑ i ∈ Nat.primesLE 2373, approxBitsLo i) = 426034 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2373).trans prefix0_2374
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2374 : thetaFold 0 2374 3 = 0 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2377 : thetaBlock 0 0 2377 = 426034 :=
  thetaBlock_increment prefix0_2374 ((thetaFold_eq 0 2374 3).symm.trans thetaStep0_2374) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2376 : (∑ i ∈ Nat.primesLE 2376, approxBitsLo i) = 426034 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2376).trans prefix0_2377
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2377 : thetaFold 0 2377 4 = 1434 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2381 : thetaBlock 0 0 2381 = 427468 :=
  thetaBlock_increment prefix0_2377 ((thetaFold_eq 0 2377 4).symm.trans thetaStep0_2377) rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaCut0_2380 : (∑ i ∈ Nat.primesLE 2380, approxBitsLo i) = 427468 := by simpa only [thetaCoeff,if_true] using (thetaBlock_prefix 0 2380).trans prefix0_2381
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem thetaStep0_2381 : thetaFold 0 2381 14 = 5740 := by decide +kernel
set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
theorem prefix0_2395 : thetaBlock 0 0 2395 = 433208 :=
  thetaBlock_increment prefix0_2381 ((thetaFold_eq 0 2381 14).symm.trans thetaStep0_2381) rfl
end FactorialSeparation
