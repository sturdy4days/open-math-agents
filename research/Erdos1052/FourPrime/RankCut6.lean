import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut6

def scenario : Scenario := ⟨false,true,true,false⟩

def values : Array ℕ := #[
  1000000000000, 1426892755763, 1494127981336, 1530023640753, 1555409450653, 1579131806864, 1590407449941, 1607301521580,
  1619799519311, 1627142382157, 1635272553822, 1644091162807, 1649518964163, 1658187329875, 1662838478066, 1669198418038,
  1674138694000, 1678785621029, 1684015798989, 1688150733718, 1691245217857, 1694209782891, 1697017431002, 1700371952578,
  1704825987529, 1706650810335, 1709574650845, 1711792561016, 1716098723508, 1718165585816, 1719161193896, 1721085861070,
  1722920052238, 1725144534656, 1727728708281, 1728970013927, 1731384002446, 1733713629707, 1734847052447, 1735937140745,
  1737354084912, 1739402703091, 1740400297185, 1742343057226, 1743283735974, 1744195778752, 1745676358692, 1747411160394,
  1748253510826, 1748803819305, 1750929528601, 1751706524395, 1753228767643, 1754217297277, 1754459128576, 1755868287324,
  1757014269077, 1758128989428, 1759436507336, 1760713882666, 1760923103755, 1762342413267, 1763334035727, 1764112183595,
  1765249318599, 1765805741193, 1766531015779, 1767416991989, 1768284540749, 1769133437128, 1769962041788, 1770287304459,
  1770764044835, 1771545090975, 1772307285135, 1772905608135, 1773491797678, 1774208247224, 1774909700406, 1775182919840,
  1775587295083, 1776115325609, 1776630846919, 1777264940249, 1777885001376, 1778493313258, 1778849784821, 1779432579543,
  1780006245301, 1780566569692, 1781007063596, 1781546344608, 1782285445974, 1782595086053, 1783101740466, 1783401844164,
  1783500178549, 1784075132736, 1784637292831, 1785098230849, 1785460118904, 1785724270314, 1785984890484, 1786154093784,
  1786403746705, 1786566801191, 1786807666711, 1787199308139, 1787429934815, 1787656358587, 1788099811898, 1788316306980,
  1788813248242, 1789090441030, 1789295257236, 1789494896461, 1789822062782, 1789950423234, 1790202535348, 1790572305616,
  1790753271735, 1791048409688, 1791163881284, 1791390592442, 1791667578091, 1791940125188, 1792312624377, 1792469873371,
  1792724769108, 1792924140570, 1793070389196, 1793308950231, 1793494972473, 1793722647675, 1793901067953, 1793988486469,
  1794116375079, 1794365901889, 1794529765687, 1794609580273, 1794765979122, 1794880341132, 1795028518743, 1795064458996,
  1795205811032, 1795413491822, 1795547449069, 1795612717034, 1795708606933, 1795864254076, 1795955174036, 1796073485984,
  1796216535490, 1796327826931, 1796491533628, 1796570643010, 1796647515346, 1796823057830, 1796920128816, 1796990936443,
  1797105850178, 1797193941256, 1797236783991, 1797278230002, 1797378299509, 1797456352991, 1797493558786, 1797583434173,
  1797635769079, 1797686156988, 1797783237671, 1797861129202, 1797890980539, 1797976966957, 1798017567908, 1798069891782,
  1798132475096, 1798168299294, 1798225448501, 1798268777121, 1798330555577, 1798369300588, 1798405906062, 1798458061792,
  1798498774283, 1798528970985, 1798564289282, 1798583523040, 1798595257749, 1798600698374, 1798610704213, 1798628563877,
  1798636429551, 1798654060147, 1798662993994, 1798680496564, 1798686778192, 1798691375286, 1798693680089, 1798698689752,
  1798699019201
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1798699019201 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1798699019201/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1798699019201/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut6
