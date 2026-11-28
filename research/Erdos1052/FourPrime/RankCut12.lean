import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut12

def scenario : Scenario := ⟨false,false,true,true⟩

def values : Array ℕ := #[
  1000000000000, 1351003652079, 1415463975390, 1455896841967, 1485135412218, 1511192607710, 1521983137286, 1540490790960,
  1554410379396, 1565058462849, 1574478334650, 1584440284333, 1589671154324, 1598085300279, 1603633192610, 1610771628535,
  1616489131780, 1622779254252, 1627819225182, 1631816174765, 1635548368357, 1638438484788, 1641848309831, 1645720701181,
  1650031580051, 1651797751660, 1654627617706, 1657324457814, 1661493601073, 1663001840809, 1664445744486, 1666760420978,
  1669432071419, 1671153529024, 1674071119414, 1675668877207, 1678396832877, 1680655164369, 1682482575718, 1683889804145,
  1685610008663, 1687263004602, 1688555138990, 1690748888344, 1691966987051, 1692857303568, 1694585981729, 1696270011320,
  1697359446820, 1698162481122, 1700483777340, 1701492813368, 1702970657086, 1703693437928, 1704161766031, 1705759274813,
  1707094354992, 1708174197426, 1709232104915, 1710473031151, 1710676282249, 1711859093331, 1712822310190, 1713955162834,
  1715242308633, 1715961910936, 1716666713019, 1717872575843, 1718547630925, 1719372650218, 1720017924263, 1720650154952,
  1721113527987, 1721872081179, 1722613288893, 1723338765271, 1723908204909, 1724742390432, 1725425660148, 1725824329314,
  1726477909160, 1726862284867, 1727488796702, 1728227471561, 1728951544259, 1729543113322, 1730120963045, 1730801958908,
  1731472220080, 1732017266547, 1732338359554, 1732968774393, 1733688344871, 1733989542076, 1734581417027, 1734970755605,
  1735161400934, 1735720434528, 1736267358112, 1736804690452, 1737244216719, 1737500824501, 1737838267827, 1738002909740,
  1738327628722, 1738566064059, 1738956053247, 1739337206320, 1739562109255, 1739855221552, 1740286817118, 1740567877727,
  1741051550551, 1741321342231, 1741653898015, 1741848221692, 1742102966923, 1742289839119, 1742535843564, 1742895768171,
  1743130732969, 1743359997745, 1743529199871, 1743804725453, 1744074353353, 1744392133453, 1744703264614, 1744957608020,
  1745255031476, 1745497967487, 1745640473183, 1745872723852, 1746053704371, 1746275357140, 1746492779157, 1746620791108,
  1746786998543, 1747029942754, 1747228831263, 1747345124966, 1747534858171, 1747682922641, 1747791276824, 1747896417199,
  1748034054996, 1748269606811, 1748433179329, 1748496734695, 1748652265464, 1748803833891, 1748892371303, 1749036028494,
  1749147707357, 1749310746288, 1749470168128, 1749547206901, 1749622284911, 1749817342974, 1749911874540, 1750003467518,
  1750137436739, 1750244713906, 1750306876040, 1750367322545, 1750445170423, 1750521030809, 1750557572101, 1750663009014,
  1750731092766, 1750780165932, 1750890276899, 1750966136725, 1750994888492, 1751078632044, 1751145058915, 1751221930969,
  1751294999235, 1751329890290, 1751385383600, 1751438059481, 1751508018652, 1751536288761, 1751571940958, 1751622738454,
  1751670177292, 1751714077319, 1751748476296, 1751773493903, 1751790578202, 1751795877246, 1751810656590, 1751832270006,
  1751839931033, 1751864136461, 1751875859788, 1751892907079, 1751901211539, 1751905689057, 1751909029187, 1751913908548,
  1751914391773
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1751914391773 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1751914391773/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1751914391773/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut12
