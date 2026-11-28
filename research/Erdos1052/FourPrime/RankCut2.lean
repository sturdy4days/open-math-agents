import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut2

def scenario : Scenario := ⟨false,true,false,false⟩

def values : Array ℕ := #[
  1000000000000, 1347620935997, 1424686783505, 1458914153713, 1487446708522, 1510132529706, 1523502914556, 1539686294093,
  1551658531753, 1560379703076, 1568176288667, 1578071613398, 1584619667756, 1592946982017, 1597415133680, 1604566748190,
  1609315735757, 1614672403827, 1620552141485, 1624531247461, 1627509113168, 1631074538527, 1634462507428, 1638327547357,
  1642619060250, 1644377297597, 1647765451931, 1650436977755, 1654588794961, 1657083465433, 1658043678873, 1660358117617,
  1662127590171, 1664273582723, 1667188143304, 1668385952916, 1670715353948, 1673712394537, 1675167196500, 1676571677760,
  1677940165365, 1679918725037, 1681202298735, 1683078977711, 1683987660200, 1684868680743, 1686298900218, 1687974694353,
  1689057021628, 1689851784353, 1691905836164, 1692656639494, 1694127568046, 1695082774425, 1695316453610, 1696907057258,
  1698234879348, 1699312307696, 1700576083726, 1701810725571, 1702213745104, 1703585734689, 1704544296353, 1705296500691,
  1706579414821, 1707297843954, 1708173371481, 1709030079319, 1709868968462, 1710689821411, 1711651127242, 1711965674223,
  1712426708518, 1713182023307, 1713919107191, 1714497718603, 1715204770003, 1716035615807, 1716714069784, 1716978330916,
  1717369447528, 1718007427595, 1718506082961, 1719240766727, 1719840584088, 1720429035794, 1720889627749, 1721453433304,
  1722118855268, 1722769712120, 1723195907674, 1723717683725, 1724535009254, 1724834616231, 1725324853794, 1725615233394,
  1725710381503, 1726451559752, 1726995562723, 1727441612975, 1727879398134, 1728135030715, 1728387245938, 1728633315168,
  1729035800916, 1729272202155, 1729505343198, 1729884424817, 1730256525097, 1730548420318, 1730977707200, 1731187286194,
  1731668352318, 1732003943987, 1732202224894, 1732459632102, 1732776370889, 1732900640202, 1733144716930, 1733502701780,
  1733736181755, 1734079276282, 1734191074993, 1734410574991, 1734678750363, 1734942628363, 1735354420039, 1735506671791,
  1735753467154, 1735946502758, 1736135120147, 1736366106168, 1736546221656, 1736766667498, 1736939422405, 1737066445050,
  1737231177045, 1737472792228, 1737631460475, 1737708744418, 1737860184402, 1737970920390, 1738150388021, 1738220505079,
  1738357380948, 1738558485149, 1738720901608, 1738784103933, 1738907767911, 1739058491711, 1739146535742, 1739261105314,
  1739399629958, 1739507401091, 1739718599189, 1739795208547, 1739869651555, 1740039646524, 1740133649862, 1740224938202,
  1740358404945, 1740443714360, 1740485204244, 1740545430081, 1740642340798, 1740717930447, 1740753961806, 1740841000193,
  1740891683099, 1740940480466, 1741034496704, 1741125117075, 1741154026379, 1741237299280, 1741289968321, 1741365996262,
  1741426605951, 1741461300399, 1741516647350, 1741558609559, 1741618439769, 1741665407717, 1741709888552, 1741760400036,
  1741799829036, 1741836477091, 1741870682098, 1741889309576, 1741900674388, 1741905943515, 1741920319151, 1741937615897,
  1741945233652, 1741965876071, 1741974528351, 1741993955954, 1742000039612, 1742007667389, 1742010961869, 1742015813661,
  1742016163223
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1742016163223 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1742016163223/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1742016163223/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut2
