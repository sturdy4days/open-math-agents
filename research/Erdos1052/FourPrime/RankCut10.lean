import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut10

def scenario : Scenario := ⟨false,true,false,true⟩

def values : Array ℕ := #[
  1000000000000, 1399084330372, 1469435785812, 1504738227879, 1530206206987, 1553544175457, 1567298917574, 1581421409561,
  1593718169641, 1602675739179, 1610683660936, 1620847210773, 1627572758302, 1634941186530, 1639527130233, 1646867279807,
  1651741462975, 1657239346678, 1662405675763, 1666487548966, 1669542323155, 1672482877611, 1675956857396, 1679241763411,
  1683640448942, 1685442595031, 1688915362285, 1691653604550, 1695909105754, 1697962858406, 1698946759816, 1700836603865,
  1702649215047, 1704404924960, 1706964526485, 1708190913876, 1710182510831, 1713250350237, 1714739518854, 1716177178048,
  1717577993311, 1719262338701, 1720575973631, 1722496604337, 1723426568124, 1724029867965, 1725204315344, 1726918772534,
  1728026070704, 1728839169782, 1730940611611, 1731708737087, 1732964871902, 1733700382995, 1733939385892, 1735566226891,
  1736924299606, 1737804122547, 1738880380460, 1740142831756, 1740554929024, 1741758399069, 1742738439460, 1743507498625,
  1744819159326, 1745369142148, 1746264193198, 1747140004897, 1747826560907, 1748665636070, 1749485516210, 1749807015948,
  1750278240959, 1750895263899, 1751497304655, 1752088602298, 1752666992976, 1753515985494, 1754071769636, 1754341781398,
  1754741409163, 1755262099574, 1755771568188, 1756522183434, 1757135007723, 1757736219895, 1758206799702, 1758782831276,
  1759462682792, 1760127653354, 1760453957654, 1760987015276, 1761717713425, 1762023780229, 1762524587805, 1762821228279,
  1762918427877, 1763580312600, 1764136014800, 1764591657728, 1765038857814, 1765212941339, 1765470567953, 1765721916708,
  1766133037967, 1766374511300, 1766612654488, 1766999869473, 1767303967825, 1767527842128, 1767966302276, 1768180359683,
  1768671705522, 1769014468320, 1769216986215, 1769479893857, 1769738680219, 1769865600354, 1770053117356, 1770418725718,
  1770657177796, 1770948636099, 1771062811832, 1771286978757, 1771560855976, 1771830344454, 1772198596141, 1772354080425,
  1772606115624, 1772803249662, 1772947285832, 1773183169567, 1773320888419, 1773546002621, 1773722415943, 1773852128535,
  1774020349042, 1774267080885, 1774429109234, 1774508029810, 1774662676824, 1774775757857, 1774922541343, 1774994141791,
  1775133913393, 1775304762608, 1775470611910, 1775535150083, 1775661427829, 1775815337335, 1775905242270, 1776022233391,
  1776135635368, 1776245682620, 1776434156034, 1776512382180, 1776562911094, 1776736491198, 1776832477034, 1776925690616,
  1777061972127, 1777149080688, 1777169997288, 1777231492525, 1777310535192, 1777368559570, 1777386935053, 1777475805102,
  1777527554594, 1777577378868, 1777673373614, 1777765901028, 1777780569168, 1777865593780, 1777919370757, 1777996998005,
  1778058882667, 1778094306939, 1778139305563, 1778182150203, 1778243238593, 1778281583584, 1778326999570, 1778378572992,
  1778418830934, 1778456249466, 1778491173588, 1778510192684, 1778521796425, 1778527176329, 1778541854194, 1778559514580,
  1778567292489, 1778588368889, 1778597203071, 1778617039114, 1778621115269, 1778628903400, 1778631182496, 1778636136283,
  1778636493193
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1778636493193 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1778636493193/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1778636493193/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut10
