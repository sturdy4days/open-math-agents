import PrimeRows
import RankScalar

/-! Check the rounded bounds for 200 blocks of one hundred integers. -/
namespace UnitaryCost.RankCut11

def scenario : Scenario := ⟨true,true,false,true⟩

def values : Array ℕ := #[
  1000000000000, 1420970789093, 1471658454473, 1500537082053, 1525933955971, 1539062880783, 1552689408666, 1564231562481,
  1572204330156, 1577457640627, 1583695543403, 1589331862956, 1594594041876, 1599441233410, 1603927601185, 1608040392918,
  1610900122621, 1614505508144, 1617875944403, 1621066843169, 1623307500547, 1626166621899, 1628878338787, 1631433563650,
  1635104373004, 1636854566731, 1639663441190, 1641793388207, 1644884521333, 1646876483011, 1647830781914, 1648741687739,
  1649612527678, 1650889550542, 1652953425887, 1653746993929, 1654906617114, 1657875298938, 1658598495858, 1659645331416,
  1661000003032, 1662306457063, 1663259834393, 1664805143428, 1665703960002, 1666287053563, 1667136619210, 1668517138378,
  1669052420903, 1669837770736, 1671359810576, 1671854630073, 1672824214394, 1673296645248, 1673527321061, 1674426698840,
  1675519851518, 1675945409815, 1676569267355, 1677381138257, 1677778372422, 1678938436938, 1679696161950, 1680437400968,
  1681522095616, 1681876239092, 1682565160570, 1683071058825, 1683565683552, 1684211501463, 1684842953335, 1684997451224,
  1685147971233, 1685742033897, 1686030797750, 1686458227099, 1686875846092, 1687420787160, 1687822489006, 1687952472494,
  1688336977202, 1688588545805, 1688956617051, 1689437502383, 1689909979623, 1690371934230, 1690712403217, 1691044838956,
  1691480985600, 1692013443312, 1692327120142, 1692737127793, 1693238880460, 1693533050296, 1693820840846, 1694011154134,
  1694104559637, 1694467941921, 1694823839076, 1695086702261, 1695430651369, 1695430651369, 1695595971612, 1695837372373,
  1696075162267, 1696229693382, 1696458379624, 1696830217844, 1696976486989, 1697191452516, 1697471437046, 1697676959253,
  1698013504217, 1698211001525, 1698340423179, 1698592798484, 1698841217611, 1698963053201, 1699083029915, 1699375410496,
  1699547159702, 1699770832788, 1699880419581, 1700042243055, 1700252769867, 1700459402221, 1700762761920, 1700862238544,
  1701056257144, 1701150965823, 1701243168270, 1701378982334, 1701511124328, 1701640127684, 1701682211957, 1701806656236,
  1701968044424, 1702165338003, 1702243301838, 1702281476191, 1702429828717, 1702502078096, 1702607682169, 1702676365432,
  1702777244089, 1702875955211, 1703035038201, 1703096943349, 1703187986333, 1703306226632, 1703363532610, 1703475744908,
  1703557166176, 1703636470786, 1703765397718, 1703815258003, 1703839404111, 1703958295294, 1704027284078, 1704094431264,
  1704203283560, 1704265975809, 1704265975809, 1704305277824, 1704362174802, 1704417817614, 1704435438890, 1704503815159,
  1704536959062, 1704568979082, 1704661031146, 1704734888025, 1704748953595, 1704789701797, 1704828469805, 1704877813770,
  1704901436134, 1704924102624, 1704956438580, 1704987193351, 1705026231992, 1705062998174, 1705097952989, 1705131144491,
  1705162225038, 1705190884724, 1705224370110, 1705236576183, 1705247701857, 1705247701857, 1705252316842, 1705260642098,
  1705268099460, 1705284842549, 1705290261476, 1705304538676, 1705308446816, 1705312911040, 1705315096190, 1705319067112,
  1705319409311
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
  change (1000000000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1705319409311 at bound
  have ratio : (∏ p ∈ Finset.range 20000, rankBonus scenario p) ≤ 1705319409311/1000000000000 := by linarith
  have hN : 0 ≤ ∏ p ∈ Finset.range 20000, rankBonus scenario p :=
    Finset.prod_nonneg fun p _ => (by norm_num : (0:ℚ)≤1).trans (rankBonus_ge_one _ _)
  calc (1000001/1000000:ℚ)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*base2^1039*charge^(limit scenario) =
         ((1000001/1000000)*base2^1039)*(∏ p ∈ Finset.range 20000, rankBonus scenario p)*charge^(limit scenario) := by ring
       _ ≤ (10533228/10000000)*(1705319409311/1000000000000)*charge^(limit scenario) :=
         mul_le_mul_of_nonneg_right (mul_le_mul scalar1040 ratio hN (by norm_num)) (by norm_num [charge])
       _ < 2 := by decide +kernel

end UnitaryCost.RankCut11
