import Conjectures.Erdos.P364.Masks

/-
Adapted from OpenAI/math d8a83e95f2784780115951f4e26343f0de305676.
https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean
SPDX-License-Identifier: Apache-2.0
See LICENSE and https://www.apache.org/licenses/LICENSE-2.0
Changes for Goldbach: port to v4.36.0, regroup sources, verify the finite EMW search and its bounds by kernel reduction.
-/

/- Slice1779.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1779 : Screened 1779 1783 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1783 : Screened 1783 1784 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1784 : Screened 1784 1786 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1786 : Screened 1786 1787 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1787 : Screened 1787 1788 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1788 : Screened 1788 1790 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1790 : Screened 1790 1791 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1791 : Screened 1791 1794 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1794 : Screened 1794 1795 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1795 : Screened 1795 1796 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1796 : Screened 1796 1798 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1798 : Screened 1798 1799 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1799 : Screened 1799 1801 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1801 : Screened 1801 1802 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1802 : Screened 1802 1803 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1803 : Screened 1803 1807 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1807 : Screened 1807 1808 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1808 : Screened 1808 1811 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1811 : Screened 1811 1814 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1814 : Screened 1814 1817 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1817 : Screened 1817 1819 :=
  screenPass (by decide +kernel)

theorem slice1779 : Screened 1779 1819 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment1779 segment1783) (Screened.join segment1784 (Screened.join segment1786 segment1787))) (Screened.join (Screened.join segment1788 segment1790) (Screened.join segment1791 (Screened.join segment1794 segment1795)))) (Screened.join (Screened.join (Screened.join segment1796 segment1798) (Screened.join segment1799 (Screened.join segment1801 segment1802))) (Screened.join (Screened.join segment1803 (Screened.join segment1807 segment1808)) (Screened.join segment1811 (Screened.join segment1814 segment1817)))))

end BealWork.Sieve
end

/- Slice1819.lean -/
section
namespace BealWork.Sieve

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1819 : Screened 1819 1822 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1822 : Screened 1822 1823 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1823 : Screened 1823 1826 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1826 : Screened 1826 1827 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1827 : Screened 1827 1831 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1831 : Screened 1831 1834 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1834 : Screened 1834 1835 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1835 : Screened 1835 1836 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1836 : Screened 1836 1838 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1838 : Screened 1838 1839 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1839 : Screened 1839 1842 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1842 : Screened 1842 1843 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1843 : Screened 1843 1846 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1846 : Screened 1846 1847 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1847 : Screened 1847 1853 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1853 : Screened 1853 1854 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1854 : Screened 1854 1857 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1857 : Screened 1857 1858 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1858 : Screened 1858 1859 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1859 : Screened 1859 1865 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1865 : Screened 1865 1866 :=
  screenPass (by decide +kernel)

set_option maxRecDepth 350000 in
set_option maxHeartbeats 750000000 in
theorem segment1866 : Screened 1866 1867 :=
  screenPass (by decide +kernel)

theorem slice1819 : Screened 1819 1867 :=
  (Screened.join (Screened.join (Screened.join (Screened.join segment1819 segment1822) (Screened.join segment1823 (Screened.join segment1826 segment1827))) (Screened.join (Screened.join segment1831 (Screened.join segment1834 segment1835)) (Screened.join segment1836 (Screened.join segment1838 segment1839)))) (Screened.join (Screened.join (Screened.join segment1842 segment1843) (Screened.join segment1846 (Screened.join segment1847 segment1853))) (Screened.join (Screened.join segment1854 (Screened.join segment1857 segment1858)) (Screened.join segment1859 (Screened.join segment1865 segment1866)))))

end BealWork.Sieve
end
