import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut14

def scenario : Scenario := ⟨false,true,true,true⟩

def values : Array ℕ := #[
  1000000000000, 1481383408628, 1541058111704, 1578081243462, 1600122668026, 1624526968704, 1636126751692, 1650869432033,
  1663706203565, 1671248103857, 1679598653956, 1688656302326, 1694231231001, 1701901438776, 1706675203269, 1713202807714,
  1718273322133, 1723042754184, 1727508390899, 1731750117399, 1734924521889, 1737220946084, 1740099872386, 1742835613484,
  1747400879762, 1749271274159, 1752268132204, 1754541430601, 1758955131577, 1760551843126, 1761572012343, 1763044851480,
  1764923759074, 1766743684231, 1768949490339, 1770220411507, 1772284329277, 1774668989111, 1775829186593, 1776945025948,
  1778395442458, 1780139428569, 1781160386268, 1783148645653, 1784111355051, 1784735898108, 1785951699780, 1787726525929,
  1788588310635, 1789151315546, 1791326068106, 1792120990346, 1793420946579, 1794182116653, 1794429457386, 1795870719780,
  1797042809447, 1797953084863, 1799066594269, 1800372741591, 1800586675240, 1801831652970, 1802845494958, 1803641078976,
  1804803694045, 1805372584537, 1806114110527, 1807019939023, 1807730025447, 1808597858332, 1809276618260, 1809609105699,
  1810096435481, 1810734546039, 1811357162375, 1811968668438, 1812418695877, 1813150870987, 1813725556652, 1814004751176,
  1814417969782, 1814821924090, 1815348680073, 1815996592098, 1816630166118, 1817251734843, 1817615974933, 1818211470406,
  1818797637971, 1819370173421, 1819707460498, 1820258459818, 1820905818198, 1821222167872, 1821739800989, 1822046407639,
  1822146872834, 1822635821278, 1823210131803, 1823681032455, 1824050742295, 1824230646087, 1824496886126, 1824669738032,
  1824924774331, 1825091344834, 1825337404245, 1825737490812, 1825894585976, 1826125882282, 1826578878498, 1826800032452,
  1827307667654, 1827590825500, 1827800049254, 1828003984621, 1828271330129, 1828402448043, 1828596167015, 1828973867572,
  1829158714786, 1829399294369, 1829517238505, 1829748804123, 1830031720735, 1830310103756, 1830636559315, 1830797170668,
  1831057516686, 1831261151187, 1831360340356, 1831603995719, 1831746251976, 1831978782985, 1832161008571, 1832250291531,
  1832380907722, 1832635756387, 1832803115037, 1832884631890, 1833044366380, 1833161167479, 1833274821207, 1833311527231,
  1833455891026, 1833632353488, 1833769162275, 1833835819595, 1833933750697, 1834092711090, 1834185566458, 1834306396906,
  1834423520424, 1834537179124, 1834704367995, 1834785160098, 1834837346450, 1835016620291, 1835115754635, 1835188067360,
  1835305423719, 1835395387275, 1835416989419, 1835459315902, 1835540948261, 1835600873704, 1835619851227, 1835711632944,
  1835765077916, 1835816534593, 1835915674436, 1835995218111, 1836010366694, 1836098176220, 1836139638004, 1836193071264,
  1836256981488, 1836293565241, 1836340036725, 1836384283724, 1836447371614, 1836477012681, 1836514393832, 1836567654751,
  1836609229945, 1836640066520, 1836676133216, 1836695774539, 1836707757907, 1836713313819, 1836723531683, 1836741769796,
  1836749802144, 1836767806335, 1836776929492, 1836794802943, 1836799012426, 1836803706926, 1836806060566, 1836811176379,
  1836811512809
]

def w (j : ℕ) := values.getD j 0

set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

def verifiedRow (j : ℕ) : Prop := rankRunList scenario (w j) (primeRow j) ≤ w (j+1)

instance (j : ℕ) : Decidable (verifiedRow j) := inferInstanceAs (Decidable (rankRunList scenario (w j) (primeRow j) ≤ w (j+1)))

theorem band0 : ∀ k : Fin 10, verifiedRow (0+k.val) := by decide +kernel
theorem band1 : ∀ k : Fin 10, verifiedRow (10+k.val) := by decide +kernel
theorem band2 : ∀ k : Fin 10, verifiedRow (20+k.val) := by decide +kernel
theorem band3 : ∀ k : Fin 10, verifiedRow (30+k.val) := by decide +kernel
theorem band4 : ∀ k : Fin 10, verifiedRow (40+k.val) := by decide +kernel
theorem band5 : ∀ k : Fin 10, verifiedRow (50+k.val) := by decide +kernel
theorem band6 : ∀ k : Fin 10, verifiedRow (60+k.val) := by decide +kernel
theorem band7 : ∀ k : Fin 10, verifiedRow (70+k.val) := by decide +kernel
theorem band8 : ∀ k : Fin 10, verifiedRow (80+k.val) := by decide +kernel
theorem band9 : ∀ k : Fin 10, verifiedRow (90+k.val) := by decide +kernel
theorem band10 : ∀ k : Fin 10, verifiedRow (100+k.val) := by decide +kernel
theorem band11 : ∀ k : Fin 10, verifiedRow (110+k.val) := by decide +kernel
theorem band12 : ∀ k : Fin 10, verifiedRow (120+k.val) := by decide +kernel
theorem band13 : ∀ k : Fin 10, verifiedRow (130+k.val) := by decide +kernel
theorem band14 : ∀ k : Fin 10, verifiedRow (140+k.val) := by decide +kernel
theorem band15 : ∀ k : Fin 10, verifiedRow (150+k.val) := by decide +kernel
theorem band16 : ∀ k : Fin 10, verifiedRow (160+k.val) := by decide +kernel
theorem band17 : ∀ k : Fin 10, verifiedRow (170+k.val) := by decide +kernel
theorem band18 : ∀ k : Fin 10, verifiedRow (180+k.val) := by decide +kernel
theorem band19 : ∀ k : Fin 10, verifiedRow (190+k.val) := by decide +kernel

theorem compressed (i : Fin 200) : rankRunList scenario (w i) (primeRow i) ≤ w (i.val+1) := by
  apply of_ten_bands (P:=verifiedRow)
  intro j
  fin_cases j
  · exact band0
  · exact band1
  · exact band2
  · exact band3
  · exact band4
  · exact band5
  · exact band6
  · exact band7
  · exact band8
  · exact band9
  · exact band10
  · exact band11
  · exact band12
  · exact band13
  · exact band14
  · exact band15
  · exact band16
  · exact band17
  · exact band18
  · exact band19

theorem verified (j : Fin 200) : rankRunList scenario (w j) (candidateBlock j) ≤ w (j.val+1) := by
  rw [← primeRows_certified j]
  exact compressed j

theorem certificate : (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) < 2 := by
  have bound := rankJoin scenario w 200 (fun j hj => verified ⟨j,hj⟩)
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1836811512809 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1836811512809/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1836811512809/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut14
