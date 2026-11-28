import CubeCounts
import Mathlib.Data.Nat.Prime.Factorial

/-!
The unit count gives a necessary inequality 3φ(n)<n for an odd exceptional
modulus with all prime factors congruent to 2 modulo 3. This certificate checks
the totient product of the first 17,973 odd primes in this residue class.
-/

namespace InertOddSieve

def wheel : ℕ := 296489214266691978060392328585212248107003690553168884058333694131346270687306913515848199699307638853236454915578457010916092838141058199217300624307826896827021092508599488444613161579532271243343525768459735910812546404019935794406637061980513320407496717257481069182890

private theorem wheel_factor : wheel ∣ Nat.factorial 653 := by decide +kernel

/-- Every prime in the residue class 5 modulo 6 survives this test. -/
def keep (p : ℕ) : Bool := if p≤653 then decide p.Prime else decide (p.Coprime wheel)

theorem keep_prime {p : ℕ} (hp : p.Prime) : keep p = true := by
  unfold keep
  split
  · simp [hp]
  · rename_i big
    exact decide_eq_true (hp.coprime_iff_not_dvd.mpr
      (fun div => big (hp.dvd_factorial.mp (div.trans wheel_factor))))

def sample (k : ℕ) := 6*k+5
def scale : ℕ := 10^18

def step (i : ℕ) (s : ℕ × ℕ) : ℕ × ℕ :=
  let p := sample i
  if keep p then (s.1+1,(s.2*(p-1))/p) else s

def sweep (i : ℕ) : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0,s => s
  | k+1,s => sweep (i+1) k (step i s)

def state : ℕ → ℕ × ℕ
  | 0 => (0,scale)
  | n+1 => step n (state n)

theorem state_add (i k : ℕ) : state (i+k) = sweep i k (state i) := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [show i+(k+1)=(i+1)+k by omega, ih (i+1)]
    rfl

theorem advance {i k : ℕ} {s t : ℕ × ℕ} (prev : state i=s) (run : sweep i k s=t) :
    state (i+k)=t := by rw [state_add,prev,run]

end InertOddSieve

namespace InertOddSieve

def kept : ℕ → Finset ℕ
  | 0 => ∅
  | i+1 => if keep (sample i) then insert (sample i) (kept i) else kept i

theorem kept_iff {b p : ℕ} : p∈kept b ↔ ∃ k<b, sample k=p ∧ keep p=true := by
  induction b with
  | zero => simp [kept]
  | succ b ih =>
    simp only [kept]
    by_cases test : keep (sample b) = true
    · simp only [test,if_true,Finset.mem_insert,ih]
      constructor
      · rintro (rfl|⟨j,hj,eq,yes⟩)
        · exact ⟨b,by omega,rfl,test⟩
        · exact ⟨j,by omega,eq,yes⟩
      · rintro ⟨j,hj,eq,yes⟩
        by_cases e : j=b
        · exact Or.inl (e ▸ eq.symm)
        · exact Or.inr ⟨j,by omega,eq,yes⟩
    · rw [if_neg test,ih]
      constructor
      · rintro ⟨j,hj,eq,yes⟩
        exact ⟨j,by omega,eq,yes⟩
      · rintro ⟨j,hj,eq,yes⟩
        have diff : j≠b := by
          rintro rfl
          exact test (eq.symm ▸ yes)
        exact ⟨j,by omega,eq,yes⟩

def rate (p : ℕ) : ℚ := ((p-1 : ℕ) : ℚ)/p

private theorem rate_nonneg (p : ℕ) : 0≤rate p := by unfold rate; positivity

private theorem rate_mono {p q : ℕ} (hp : 0<p) (h : p≤q) : rate p ≤ rate q := by
  have hq : 0<q := by omega
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by positivity), Nat.cast_sub (by omega : 1≤p),
    Nat.cast_sub (by omega : 1≤q)]
  have comp : (p:ℚ) ≤ q := by exact_mod_cast h
  push_cast
  linarith

theorem state_safe (i : ℕ) :
    (state i).1=(kept i).card ∧ ((state i).2 : ℚ) ≤ scale*∏ p∈kept i,rate p := by
  induction i with
  | zero => simp [state,kept]
  | succ i ih =>
    have absent : sample i ∉ kept i := by
      rintro h
      obtain ⟨k,less,eq,_⟩ := kept_iff.mp h
      unfold sample at eq
      omega
    by_cases valid : keep (sample i) = true
    · simp only [kept, state, step, valid, if_true, Finset.card_insert_of_notMem absent,
        Finset.prod_insert absent, ih.1, true_and]
      let p := sample i
      have ppos : 0<p := by dsimp [p,sample]; omega
      have rd := Nat.div_mul_le_self ((state i).2*(p-1)) p
      have estimate : ((((state i).2*(p-1))/p : ℕ) : ℚ) ≤ (state i).2*rate p := by
        unfold rate
        rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
        exact_mod_cast rd
      calc
        _ ≤ _ := estimate
        _ ≤ ((scale:ℚ)*∏ j∈kept i,rate j) * rate p :=
          mul_le_mul_of_nonneg_right ih.2 (rate_nonneg p)
        _ = _ := by dsimp [p]; ring
    · simpa [kept,state,step,valid] using ih

theorem top_product {b : ℕ} (hb : 0<b) (S : Finset ℕ)
    (hs : ∀ p∈S, p.Prime ∧ p%6=5) (size : S.card≤(kept b).card) :
    (∏ p∈kept b,rate p) ≤ ∏ p∈S,rate p := by
  let V := kept b
  let r := rate (sample b)
  have r0 : 0≤r := rate_nonneg _
  have r1 : r ≤ 1 := by
    have v : 0<sample b := by unfold sample; omega
    dsimp [r,rate]
    rw [div_le_one (by positivity)]
    exact_mod_cast Nat.sub_le (sample b) 1
  have upper {p : ℕ} (pv : p∈V) : rate p ≤ r := by
    obtain ⟨k,lt,rfl,_⟩ := kept_iff.mp pv
    apply rate_mono <;> unfold sample <;> omega
  have lower {p : ℕ} (ps : p∈S) (missing : p∉V) : r ≤ rate p := by
    by_contra! bad
    have less : p<sample b := by
      by_contra! le
      exact bad.not_ge (rate_mono (by unfold sample; omega) le)
    obtain ⟨prime,mod⟩ := hs p ps
    apply missing
    apply kept_iff.mpr
    refine ⟨p/6,?_,?_,keep_prime prime⟩ <;> unfold sample at * <;> omega
  have left : (∏ p∈V \ S,rate p) ≤ r^(V \ S).card := by
    simpa using Finset.prod_le_prod (s:=V \ S) (f:=rate) (g:=fun _ => r)
      (fun p _ => rate_nonneg p) (fun p m => upper (Finset.mem_sdiff.mp m).1)
  have right : r^(S \ V).card ≤ (∏ p∈S \ V,rate p) := by
    simpa using Finset.prod_le_prod (s:=S \ V) (f:=fun _ => r) (g:=rate)
      (fun _ _ => r0) (fun p m => lower (Finset.mem_sdiff.mp m).1 (Finset.mem_sdiff.mp m).2)
  have compare := left.trans ((pow_le_pow_of_le_one r0 r1 (Finset.card_sdiff_le_card_sdiff_iff.mpr size)).trans right)
  calc
    _ = (∏ p∈V \ S, rate p)*(∏ p∈V ∩ S, rate p) := by
      rw [← Finset.prod_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    _ ≤ (∏ p∈S \ V, rate p)*(∏ p∈V ∩ S, rate p) :=
      mul_le_mul_of_nonneg_right compare (Finset.prod_nonneg fun p _ => rate_nonneg p)
    _ = _ := by rw [Finset.inter_comm V S, ← Finset.prod_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]

theorem odd_support_from_state {b K low n : ℕ} (hb : 0<b)
    (verified : state b=(K,low)) (ineq : scale < 3*low)
    (hn : 1<n) (odd : Odd n) (inert : ∀ p∈n.primeFactors,p%3=2)
    (hit : 3*OMA.S_oeis_a123365.cubes n=n+2) : K<n.primeFactors.card := by
  by_contra! small
  have inv := state_safe b
  rw [verified] at inv
  have units := CubeCounts.inert_totient_obstruction hn inert hit
  have compare := top_product hb n.primeFactors (by
    intro p hp
    have pri := Nat.prime_of_mem_primeFactors hp
    refine ⟨pri,?_⟩
    have two : p≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := odd
      have dvd := Nat.dvd_of_mem_primeFactors hp
      omega
    have mod := pri.eq_two_or_odd.resolve_left two
    have im := inert p hp
    omega) (by simpa only [← inv.1] using small)
  have ratio : ((scale:ℚ)/3) < scale*∏ p∈n.primeFactors,rate p := by
    have v : (scale : ℚ)<3*low := by exact_mod_cast ineq
    calc
      _ < (low:ℚ) := by linarith
      _ ≤ _ := inv.2.trans (mul_le_mul_of_nonneg_left compare (by positivity))
  have pos : (0:ℚ)<scale := by decide +kernel
  have lower : (1:ℚ)/3 < ∏ p∈n.primeFactors,rate p := by
    apply lt_of_mul_lt_mul_left (a:= (scale:ℚ)) _ pos.le
    linarith
  have exactProd : ∏ p∈n.primeFactors,rate p = (n.totient:ℚ)/n := by
    unfold rate
    rw [Finset.prod_div_distrib,div_eq_div_iff (by
      exact Finset.prod_ne_zero_iff.mpr (fun p m => by
        exact_mod_cast (Nat.prime_of_mem_primeFactors m).ne_zero)) (by exact_mod_cast (by omega : n≠0))]
    have exactNat : (∏ p∈n.primeFactors,(p-1))*n = n.totient*(∏ p∈n.primeFactors,p) := by
      rw [mul_comm _ n, Nat.totient_mul_prod_primeFactors]
    simpa only [Nat.cast_mul,Nat.cast_prod] using congrArg (fun v : ℕ => (v : ℚ)) exactNat
  rw [exactProd, lt_div_iff₀ (by exact_mod_cast (by omega : 0<n))] at lower
  exact (Nat.not_lt_of_ge (by exact_mod_cast (show (n:ℚ) ≤ 3*n.totient by linarith))) units

end InertOddSieve

namespace InertOddSieve

private theorem start : state 0 = (0,1000000000000000000) := rfl

private theorem stage256 : state 256 = (124,442635406223375586) :=
  advance (k:=256) start (by decide +kernel)

private theorem stage512 : state 512 = (224,423175303182131214) :=
  advance (k:=256) stage256 (by decide +kernel)

private theorem stage768 : state 768 = (314,413262048285705137) :=
  advance (k:=256) stage512 (by decide +kernel)

private theorem stage1024 : state 1024 = (406,406202592726149692) :=
  advance (k:=256) stage768 (by decide +kernel)

private theorem stage1280 : state 1280 = (493,401115645843684489) :=
  advance (k:=256) stage1024 (by decide +kernel)

private theorem stage1536 : state 1536 = (572,397364537004553579) :=
  advance (k:=256) stage1280 (by decide +kernel)

private theorem stage1792 : state 1792 = (661,393822780939708666) :=
  advance (k:=256) stage1536 (by decide +kernel)

private theorem stage2048 : state 2048 = (743,391039855551182989) :=
  advance (k:=256) stage1792 (by decide +kernel)

private theorem stage2304 : state 2304 = (823,388650524895722316) :=
  advance (k:=256) stage2048 (by decide +kernel)

private theorem stage2560 : state 2560 = (906,386445609980664725) :=
  advance (k:=256) stage2304 (by decide +kernel)

private theorem stage2816 : state 2816 = (985,384553930892170887) :=
  advance (k:=256) stage2560 (by decide +kernel)

private theorem stage3072 : state 3072 = (1059,382946829324245464) :=
  advance (k:=256) stage2816 (by decide +kernel)

private theorem stage3328 : state 3328 = (1132,381494333278273046) :=
  advance (k:=256) stage3072 (by decide +kernel)

private theorem stage3584 : state 3584 = (1211,380042297594385566) :=
  advance (k:=256) stage3328 (by decide +kernel)

private theorem stage3840 : state 3840 = (1296,378596288739820633) :=
  advance (k:=256) stage3584 (by decide +kernel)

private theorem stage4096 : state 4096 = (1371,377404314356304954) :=
  advance (k:=256) stage3840 (by decide +kernel)

private theorem stage4352 : state 4352 = (1440,376377967750439656) :=
  advance (k:=256) stage4096 (by decide +kernel)

private theorem stage4608 : state 4608 = (1521,375242705510063824) :=
  advance (k:=256) stage4352 (by decide +kernel)

private theorem stage4864 : state 4864 = (1595,374265227173997422) :=
  advance (k:=256) stage4608 (by decide +kernel)

private theorem stage5120 : state 5120 = (1665,373390371241030999) :=
  advance (k:=256) stage4864 (by decide +kernel)

private theorem stage5376 : state 5376 = (1739,372514204236459942) :=
  advance (k:=256) stage5120 (by decide +kernel)

private theorem stage5632 : state 5632 = (1821,371590175604535645) :=
  advance (k:=256) stage5376 (by decide +kernel)

private theorem stage5888 : state 5888 = (1896,370785085220567038) :=
  advance (k:=256) stage5632 (by decide +kernel)

private theorem stage6144 : state 6144 = (1968,370047106078980452) :=
  advance (k:=256) stage5888 (by decide +kernel)

private theorem stage6400 : state 6400 = (2034,369398966278376811) :=
  advance (k:=256) stage6144 (by decide +kernel)

private theorem stage6656 : state 6656 = (2108,368702056306255160) :=
  advance (k:=256) stage6400 (by decide +kernel)

private theorem stage6912 : state 6912 = (2173,368113821927817702) :=
  advance (k:=256) stage6656 (by decide +kernel)

private theorem stage7168 : state 7168 = (2254,367407909296626454) :=
  advance (k:=256) stage6912 (by decide +kernel)

private theorem stage7424 : state 7424 = (2324,366821284483030280) :=
  advance (k:=256) stage7168 (by decide +kernel)

private theorem stage7680 : state 7680 = (2397,366230480753081474) :=
  advance (k:=256) stage7424 (by decide +kernel)

private theorem stage7936 : state 7936 = (2466,365691707974076457) :=
  advance (k:=256) stage7680 (by decide +kernel)

private theorem stage8192 : state 8192 = (2537,365155369897253321) :=
  advance (k:=256) stage7936 (by decide +kernel)

private theorem stage8448 : state 8448 = (2608,364636095808187918) :=
  advance (k:=256) stage8192 (by decide +kernel)

private theorem stage8704 : state 8704 = (2679,364133279648554509) :=
  advance (k:=256) stage8448 (by decide +kernel)

private theorem stage8960 : state 8960 = (2749,363652479517550078) :=
  advance (k:=256) stage8704 (by decide +kernel)

private theorem stage9216 : state 9216 = (2817,363198946774438519) :=
  advance (k:=256) stage8960 (by decide +kernel)

private theorem stage9472 : state 9472 = (2889,362732461429426736) :=
  advance (k:=256) stage9216 (by decide +kernel)

private theorem stage9728 : state 9728 = (2966,362247560876802673) :=
  advance (k:=256) stage9472 (by decide +kernel)

private theorem stage9984 : state 9984 = (3036,361818980051531884) :=
  advance (k:=256) stage9728 (by decide +kernel)

private theorem stage10240 : state 10240 = (3102,361425260050231046) :=
  advance (k:=256) stage9984 (by decide +kernel)

private theorem stage10496 : state 10496 = (3172,361018725826351349) :=
  advance (k:=256) stage10240 (by decide +kernel)

private theorem stage10752 : state 10752 = (3239,360639411375892199) :=
  advance (k:=256) stage10496 (by decide +kernel)

private theorem stage11008 : state 11008 = (3308,360258630851263188) :=
  advance (k:=256) stage10752 (by decide +kernel)

private theorem stage11264 : state 11264 = (3384,359849289241650790) :=
  advance (k:=256) stage11008 (by decide +kernel)

private theorem stage11520 : state 11520 = (3449,359507163272862510) :=
  advance (k:=256) stage11264 (by decide +kernel)

private theorem stage11776 : state 11776 = (3520,359141986147168365) :=
  advance (k:=256) stage11520 (by decide +kernel)

private theorem stage12032 : state 12032 = (3589,358795365942378288) :=
  advance (k:=256) stage11776 (by decide +kernel)

private theorem stage12288 : state 12288 = (3656,358466262476314472) :=
  advance (k:=256) stage12032 (by decide +kernel)

private theorem stage12544 : state 12544 = (3721,358153624712734103) :=
  advance (k:=256) stage12288 (by decide +kernel)

private theorem stage12800 : state 12800 = (3791,357823780566249691) :=
  advance (k:=256) stage12544 (by decide +kernel)

private theorem stage13056 : state 13056 = (3860,357505424295682836) :=
  advance (k:=256) stage12800 (by decide +kernel)

private theorem stage13312 : state 13312 = (3929,357193793817898224) :=
  advance (k:=256) stage13056 (by decide +kernel)

private theorem stage13568 : state 13568 = (4001,356875044586232082) :=
  advance (k:=256) stage13312 (by decide +kernel)

private theorem stage13824 : state 13824 = (4068,356584270226454538) :=
  advance (k:=256) stage13568 (by decide +kernel)

private theorem stage14080 : state 14080 = (4136,356294992337287996) :=
  advance (k:=256) stage13824 (by decide +kernel)

private theorem stage14336 : state 14336 = (4201,356023419680869285) :=
  advance (k:=256) stage14080 (by decide +kernel)

private theorem stage14592 : state 14592 = (4267,355752821434404906) :=
  advance (k:=256) stage14336 (by decide +kernel)

private theorem stage14848 : state 14848 = (4332,355491076113980807) :=
  advance (k:=256) stage14592 (by decide +kernel)

private theorem stage15104 : state 15104 = (4401,355218139658629914) :=
  advance (k:=256) stage14848 (by decide +kernel)

private theorem stage15360 : state 15360 = (4465,354969394255487809) :=
  advance (k:=256) stage15104 (by decide +kernel)

private theorem stage15616 : state 15616 = (4535,354702083550953930) :=
  advance (k:=256) stage15360 (by decide +kernel)

private theorem stage15872 : state 15872 = (4601,354454445956874226) :=
  advance (k:=256) stage15616 (by decide +kernel)

private theorem stage16128 : state 16128 = (4666,354214466396669207) :=
  advance (k:=256) stage15872 (by decide +kernel)

private theorem stage16384 : state 16384 = (4728,353989262606950591) :=
  advance (k:=256) stage16128 (by decide +kernel)

private theorem stage16640 : state 16640 = (4801,353728454758883492) :=
  advance (k:=256) stage16384 (by decide +kernel)

private theorem stage16896 : state 16896 = (4863,353510639600488740) :=
  advance (k:=256) stage16640 (by decide +kernel)

private theorem stage17152 : state 17152 = (4934,353264842981918955) :=
  advance (k:=256) stage16896 (by decide +kernel)

private theorem stage17408 : state 17408 = (4993,353063934796970912) :=
  advance (k:=256) stage17152 (by decide +kernel)

private theorem stage17664 : state 17664 = (5060,352839081698350288) :=
  advance (k:=256) stage17408 (by decide +kernel)

private theorem stage17920 : state 17920 = (5124,352627568450103652) :=
  advance (k:=256) stage17664 (by decide +kernel)

private theorem stage18176 : state 18176 = (5191,352409556824534769) :=
  advance (k:=256) stage17920 (by decide +kernel)

private theorem stage18432 : state 18432 = (5252,352213756290619452) :=
  advance (k:=256) stage18176 (by decide +kernel)

private theorem stage18688 : state 18688 = (5326,351979816180800640) :=
  advance (k:=256) stage18432 (by decide +kernel)

private theorem stage18944 : state 18944 = (5393,351770989124257966) :=
  advance (k:=256) stage18688 (by decide +kernel)

private theorem stage19200 : state 19200 = (5459,351568112760484303) :=
  advance (k:=256) stage18944 (by decide +kernel)

private theorem stage19456 : state 19456 = (5527,351361978179449944) :=
  advance (k:=256) stage19200 (by decide +kernel)

private theorem stage19712 : state 19712 = (5595,351158671090232000) :=
  advance (k:=256) stage19456 (by decide +kernel)

private theorem stage19968 : state 19968 = (5657,350975849274190696) :=
  advance (k:=256) stage19712 (by decide +kernel)

private theorem stage20224 : state 20224 = (5725,350778045594162673) :=
  advance (k:=256) stage19968 (by decide +kernel)

private theorem stage20480 : state 20480 = (5800,350562619434500372) :=
  advance (k:=256) stage20224 (by decide +kernel)

private theorem stage20736 : state 20736 = (5866,350375550761760337) :=
  advance (k:=256) stage20480 (by decide +kernel)

private theorem stage20992 : state 20992 = (5931,350193698527477335) :=
  advance (k:=256) stage20736 (by decide +kernel)

private theorem stage21248 : state 21248 = (5988,350036238762733590) :=
  advance (k:=256) stage20992 (by decide +kernel)

private theorem stage21504 : state 21504 = (6064,349828909647610866) :=
  advance (k:=256) stage21248 (by decide +kernel)

private theorem stage21760 : state 21760 = (6130,349651096505501847) :=
  advance (k:=256) stage21504 (by decide +kernel)

private theorem stage22016 : state 22016 = (6188,349496776105224151) :=
  advance (k:=256) stage21760 (by decide +kernel)

private theorem stage22272 : state 22272 = (6254,349323289930352826) :=
  advance (k:=256) stage22016 (by decide +kernel)

private theorem stage22528 : state 22528 = (6321,349149193825953069) :=
  advance (k:=256) stage22272 (by decide +kernel)

private theorem stage22784 : state 22784 = (6387,348979714351085833) :=
  advance (k:=256) stage22528 (by decide +kernel)

private theorem stage23040 : state 23040 = (6461,348791939719384999) :=
  advance (k:=256) stage22784 (by decide +kernel)

private theorem stage23296 : state 23296 = (6524,348633914091397426) :=
  advance (k:=256) stage23040 (by decide +kernel)

private theorem stage23552 : state 23552 = (6587,348477692133782818) :=
  advance (k:=256) stage23296 (by decide +kernel)

private theorem stage23808 : state 23808 = (6656,348308488594149647) :=
  advance (k:=256) stage23552 (by decide +kernel)

private theorem stage24064 : state 24064 = (6708,348182386239426553) :=
  advance (k:=256) stage23808 (by decide +kernel)

private theorem stage24320 : state 24320 = (6773,348026475210279492) :=
  advance (k:=256) stage24064 (by decide +kernel)

private theorem stage24576 : state 24576 = (6840,347867559805524513) :=
  advance (k:=256) stage24320 (by decide +kernel)

private theorem stage24832 : state 24832 = (6892,347745573786586107) :=
  advance (k:=256) stage24576 (by decide +kernel)

private theorem stage25088 : state 25088 = (6966,347573767968134465) :=
  advance (k:=256) stage24832 (by decide +kernel)

private theorem stage25344 : state 25344 = (7032,347422195786416810) :=
  advance (k:=256) stage25088 (by decide +kernel)

private theorem stage25600 : state 25600 = (7099,347269882608160788) :=
  advance (k:=256) stage25344 (by decide +kernel)

private theorem stage25856 : state 25856 = (7160,347132697598442615) :=
  advance (k:=256) stage25600 (by decide +kernel)

private theorem stage26112 : state 26112 = (7220,346999109321060208) :=
  advance (k:=256) stage25856 (by decide +kernel)

private theorem stage26368 : state 26368 = (7283,346860251633444132) :=
  advance (k:=256) stage26112 (by decide +kernel)

private theorem stage26624 : state 26624 = (7351,346711947656279568) :=
  advance (k:=256) stage26368 (by decide +kernel)

private theorem stage26880 : state 26880 = (7413,346578041084197705) :=
  advance (k:=256) stage26624 (by decide +kernel)

private theorem stage27136 : state 27136 = (7480,346434773170361736) :=
  advance (k:=256) stage26880 (by decide +kernel)

private theorem stage27392 : state 27392 = (7546,346295056171002983) :=
  advance (k:=256) stage27136 (by decide +kernel)

private theorem stage27648 : state 27648 = (7601,346179755192043546) :=
  advance (k:=256) stage27392 (by decide +kernel)

private theorem stage27904 : state 27904 = (7664,346048975117768691) :=
  advance (k:=256) stage27648 (by decide +kernel)

private theorem stage28160 : state 28160 = (7723,345927598452862056) :=
  advance (k:=256) stage27904 (by decide +kernel)

private theorem stage28416 : state 28416 = (7793,345784974319417099) :=
  advance (k:=256) stage28160 (by decide +kernel)

private theorem stage28672 : state 28672 = (7859,345651767211735388) :=
  advance (k:=256) stage28416 (by decide +kernel)

private theorem stage28928 : state 28928 = (7926,345517760220744817) :=
  advance (k:=256) stage28672 (by decide +kernel)

private theorem stage29184 : state 29184 = (7994,345383007668467183) :=
  advance (k:=256) stage28928 (by decide +kernel)

private theorem stage29440 : state 29440 = (8058,345257419160304040) :=
  advance (k:=256) stage29184 (by decide +kernel)

private theorem stage29696 : state 29696 = (8113,345150386039919295) :=
  advance (k:=256) stage29440 (by decide +kernel)

private theorem stage29952 : state 29952 = (8180,345021205929440865) :=
  advance (k:=256) stage29696 (by decide +kernel)

private theorem stage30208 : state 30208 = (8242,344902641834501398) :=
  advance (k:=256) stage29952 (by decide +kernel)

private theorem stage30464 : state 30464 = (8309,344775726166961645) :=
  advance (k:=256) stage30208 (by decide +kernel)

private theorem stage30720 : state 30720 = (8372,344657395912100980) :=
  advance (k:=256) stage30464 (by decide +kernel)

private theorem stage30976 : state 30976 = (8440,344530829528801249) :=
  advance (k:=256) stage30720 (by decide +kernel)

private theorem stage31232 : state 31232 = (8504,344412716743046121) :=
  advance (k:=256) stage30976 (by decide +kernel)

private theorem stage31488 : state 31488 = (8559,344312081919815586) :=
  advance (k:=256) stage31232 (by decide +kernel)

private theorem stage31744 : state 31744 = (8614,344212254639455224) :=
  advance (k:=256) stage31488 (by decide +kernel)

private theorem stage32000 : state 32000 = (8676,344100671048748545) :=
  advance (k:=256) stage31744 (by decide +kernel)

private theorem stage32256 : state 32256 = (8737,343991784539231548) :=
  advance (k:=256) stage32000 (by decide +kernel)

private theorem stage32512 : state 32512 = (8796,343887319283843538) :=
  advance (k:=256) stage32256 (by decide +kernel)

private theorem stage32768 : state 32768 = (8855,343783699209057469) :=
  advance (k:=256) stage32512 (by decide +kernel)

private theorem stage33024 : state 33024 = (8918,343673970623805601) :=
  advance (k:=256) stage32768 (by decide +kernel)

private theorem stage33280 : state 33280 = (8982,343563406744349517) :=
  advance (k:=256) stage33024 (by decide +kernel)

private theorem stage33536 : state 33536 = (9043,343458857696763390) :=
  advance (k:=256) stage33280 (by decide +kernel)

private theorem stage33792 : state 33792 = (9107,343350015193915281) :=
  advance (k:=256) stage33536 (by decide +kernel)

private theorem stage34048 : state 34048 = (9170,343243724616602454) :=
  advance (k:=256) stage33792 (by decide +kernel)

private theorem stage34304 : state 34304 = (9236,343133244979116464) :=
  advance (k:=256) stage34048 (by decide +kernel)

private theorem stage34560 : state 34560 = (9303,343021962586533470) :=
  advance (k:=256) stage34304 (by decide +kernel)

private theorem stage34816 : state 34816 = (9369,342913197620907560) :=
  advance (k:=256) stage34560 (by decide +kernel)

private theorem stage35072 : state 35072 = (9435,342805275500568053) :=
  advance (k:=256) stage34816 (by decide +kernel)

private theorem stage35328 : state 35328 = (9503,342694914127697739) :=
  advance (k:=256) stage35072 (by decide +kernel)

private theorem stage35584 : state 35584 = (9562,342599894562782929) :=
  advance (k:=256) stage35328 (by decide +kernel)

private theorem stage35840 : state 35840 = (9621,342505561454743210) :=
  advance (k:=256) stage35584 (by decide +kernel)

private theorem stage36096 : state 36096 = (9678,342415084779862606) :=
  advance (k:=256) stage35840 (by decide +kernel)

private theorem stage36352 : state 36352 = (9745,342309563124823552) :=
  advance (k:=256) stage36096 (by decide +kernel)

private theorem stage36608 : state 36608 = (9805,342215752334574195) :=
  advance (k:=256) stage36352 (by decide +kernel)

private theorem stage36864 : state 36864 = (9868,342117933342500074) :=
  advance (k:=256) stage36608 (by decide +kernel)

private theorem stage37120 : state 37120 = (9932,342019297706947766) :=
  advance (k:=256) stage36864 (by decide +kernel)

private theorem stage37376 : state 37376 = (9995,341922864234901007) :=
  advance (k:=256) stage37120 (by decide +kernel)

private theorem stage37632 : state 37632 = (10062,341821074487419211) :=
  advance (k:=256) stage37376 (by decide +kernel)

private theorem stage37888 : state 37888 = (10127,341723032012186823) :=
  advance (k:=256) stage37632 (by decide +kernel)

private theorem stage38144 : state 38144 = (10191,341627154878069354) :=
  advance (k:=256) stage37888 (by decide +kernel)

private theorem stage38400 : state 38400 = (10261,341523021066551684) :=
  advance (k:=256) stage38144 (by decide +kernel)

private theorem stage38656 : state 38656 = (10316,341441784251185160) :=
  advance (k:=256) stage38400 (by decide +kernel)

private theorem stage38912 : state 38912 = (10370,341362555862781817) :=
  advance (k:=256) stage38656 (by decide +kernel)

private theorem stage39168 : state 39168 = (10437,341264953308457848) :=
  advance (k:=256) stage38912 (by decide +kernel)

private theorem stage39424 : state 39424 = (10495,341181032863068195) :=
  advance (k:=256) stage39168 (by decide +kernel)

private theorem stage39680 : state 39680 = (10553,341097659379368295) :=
  advance (k:=256) stage39424 (by decide +kernel)

private theorem stage39936 : state 39936 = (10618,341004844913841785) :=
  advance (k:=256) stage39680 (by decide +kernel)

private theorem stage40192 : state 40192 = (10684,340911228168584698) :=
  advance (k:=256) stage39936 (by decide +kernel)

private theorem stage40448 : state 40448 = (10748,340821052425751166) :=
  advance (k:=256) stage40192 (by decide +kernel)

private theorem stage40704 : state 40704 = (10806,340739862309152281) :=
  advance (k:=256) stage40448 (by decide +kernel)

private theorem stage40960 : state 40960 = (10870,340650868524719025) :=
  advance (k:=256) stage40704 (by decide +kernel)

private theorem stage41216 : state 41216 = (10926,340573506036778576) :=
  advance (k:=256) stage40960 (by decide +kernel)

private theorem stage41472 : state 41472 = (10995,340478778185753849) :=
  advance (k:=256) stage41216 (by decide +kernel)

private theorem stage41728 : state 41728 = (11063,340386038683700019) :=
  advance (k:=256) stage41472 (by decide +kernel)

private theorem stage41984 : state 41984 = (11131,340293885682489180) :=
  advance (k:=256) stage41728 (by decide +kernel)

private theorem stage42240 : state 42240 = (11186,340219837901418327) :=
  advance (k:=256) stage41984 (by decide +kernel)

private theorem stage42496 : state 42496 = (11241,340146219270389604) :=
  advance (k:=256) stage42240 (by decide +kernel)

private theorem stage42752 : state 42752 = (11308,340057108218345752) :=
  advance (k:=256) stage42496 (by decide +kernel)

private theorem stage43008 : state 43008 = (11364,339983109938149788) :=
  advance (k:=256) stage42752 (by decide +kernel)

private theorem stage43264 : state 43264 = (11430,339896403208850611) :=
  advance (k:=256) stage43008 (by decide +kernel)

private theorem stage43520 : state 43520 = (11494,339812868666707285) :=
  advance (k:=256) stage43264 (by decide +kernel)

private theorem stage43776 : state 43776 = (11552,339737632788036615) :=
  advance (k:=256) stage43520 (by decide +kernel)

private theorem stage44032 : state 44032 = (11615,339656412785582574) :=
  advance (k:=256) stage43776 (by decide +kernel)

private theorem stage44288 : state 44288 = (11668,339588489927993960) :=
  advance (k:=256) stage44032 (by decide +kernel)

private theorem stage44544 : state 44544 = (11730,339509484162806313) :=
  advance (k:=256) stage44288 (by decide +kernel)

private theorem stage44800 : state 44800 = (11796,339425871052684873) :=
  advance (k:=256) stage44544 (by decide +kernel)

private theorem stage45056 : state 45056 = (11859,339346548269340090) :=
  advance (k:=256) stage44800 (by decide +kernel)

private theorem stage45312 : state 45312 = (11919,339271442134306585) :=
  advance (k:=256) stage45056 (by decide +kernel)

private theorem stage45568 : state 45568 = (11977,339199274897960445) :=
  advance (k:=256) stage45312 (by decide +kernel)

private theorem stage45824 : state 45824 = (12039,339122591707882115) :=
  advance (k:=256) stage45568 (by decide +kernel)

private theorem stage46080 : state 46080 = (12110,339035284408150241) :=
  advance (k:=256) stage45824 (by decide +kernel)

private theorem stage46336 : state 46336 = (12167,338965579830005332) :=
  advance (k:=256) stage46080 (by decide +kernel)

private theorem stage46592 : state 46592 = (12232,338886555545790823) :=
  advance (k:=256) stage46336 (by decide +kernel)

private theorem stage46848 : state 46848 = (12293,338812828833002006) :=
  advance (k:=256) stage46592 (by decide +kernel)

private theorem stage47104 : state 47104 = (12356,338737091870529075) :=
  advance (k:=256) stage46848 (by decide +kernel)

private theorem stage47360 : state 47360 = (12421,338659405967547792) :=
  advance (k:=256) stage47104 (by decide +kernel)

private theorem stage47616 : state 47616 = (12485,338583337355058620) :=
  advance (k:=256) stage47360 (by decide +kernel)

private theorem stage47872 : state 47872 = (12539,338519513707779316) :=
  advance (k:=256) stage47616 (by decide +kernel)

private theorem stage48128 : state 48128 = (12594,338454871000596981) :=
  advance (k:=256) stage47872 (by decide +kernel)

private theorem stage48384 : state 48384 = (12658,338380060216680646) :=
  advance (k:=256) stage48128 (by decide +kernel)

private theorem stage48640 : state 48640 = (12720,338307993320136238) :=
  advance (k:=256) stage48384 (by decide +kernel)

private theorem stage48896 : state 48896 = (12775,338244410034791905) :=
  advance (k:=256) stage48640 (by decide +kernel)

private theorem stage49152 : state 49152 = (12834,338176581014351392) :=
  advance (k:=256) stage48896 (by decide +kernel)

private theorem stage49408 : state 49408 = (12890,338112539843558312) :=
  advance (k:=256) stage49152 (by decide +kernel)

private theorem stage49664 : state 49664 = (12951,338043146610254659) :=
  advance (k:=256) stage49408 (by decide +kernel)

private theorem stage49920 : state 49920 = (13007,337979784778183456) :=
  advance (k:=256) stage49664 (by decide +kernel)

private theorem stage50176 : state 50176 = (13065,337914516001516888) :=
  advance (k:=256) stage49920 (by decide +kernel)

private theorem stage50432 : state 50432 = (13122,337850713287709299) :=
  advance (k:=256) stage50176 (by decide +kernel)

private theorem stage50688 : state 50688 = (13185,337780549807227751) :=
  advance (k:=256) stage50432 (by decide +kernel)

private theorem stage50944 : state 50944 = (13255,337703006013117082) :=
  advance (k:=256) stage50688 (by decide +kernel)

private theorem stage51200 : state 51200 = (13318,337633590541158269) :=
  advance (k:=256) stage50944 (by decide +kernel)

private theorem stage51456 : state 51456 = (13377,337568914548538914) :=
  advance (k:=256) stage51200 (by decide +kernel)

private theorem stage51712 : state 51712 = (13433,337507847054662377) :=
  advance (k:=256) stage51456 (by decide +kernel)

private theorem stage51968 : state 51968 = (13490,337445992092747698) :=
  advance (k:=256) stage51712 (by decide +kernel)

private theorem stage52224 : state 52224 = (13555,337375829159813970) :=
  advance (k:=256) stage51968 (by decide +kernel)

private theorem stage52480 : state 52480 = (13617,337309251559529591) :=
  advance (k:=256) stage52224 (by decide +kernel)

private theorem stage52736 : state 52736 = (13674,337248354040595408) :=
  advance (k:=256) stage52480 (by decide +kernel)

private theorem stage52992 : state 52992 = (13736,337182438829447653) :=
  advance (k:=256) stage52736 (by decide +kernel)

private theorem stage53248 : state 53248 = (13804,337110496231485616) :=
  advance (k:=256) stage52992 (by decide +kernel)

private theorem stage53504 : state 53504 = (13868,337043119035683961) :=
  advance (k:=256) stage53248 (by decide +kernel)

private theorem stage53760 : state 53760 = (13925,336983422496281464) :=
  advance (k:=256) stage53504 (by decide +kernel)

private theorem stage54016 : state 54016 = (13986,336919850867178745) :=
  advance (k:=256) stage53760 (by decide +kernel)

private theorem stage54272 : state 54272 = (14053,336850363492848759) :=
  advance (k:=256) stage54016 (by decide +kernel)

private theorem stage54528 : state 54528 = (14108,336793602528311450) :=
  advance (k:=256) stage54272 (by decide +kernel)

private theorem stage54784 : state 54784 = (14169,336730952098979720) :=
  advance (k:=256) stage54528 (by decide +kernel)

private theorem stage55040 : state 55040 = (14231,336667598905098001) :=
  advance (k:=256) stage54784 (by decide +kernel)

private theorem stage55296 : state 55296 = (14291,336606573854582387) :=
  advance (k:=256) stage55040 (by decide +kernel)

private theorem stage55552 : state 55552 = (14357,336539771728433595) :=
  advance (k:=256) stage55296 (by decide +kernel)

private theorem stage55808 : state 55808 = (14418,336478323644170952) :=
  advance (k:=256) stage55552 (by decide +kernel)

private theorem stage56064 : state 56064 = (14478,336418169008959478) :=
  advance (k:=256) stage55808 (by decide +kernel)

private theorem stage56320 : state 56320 = (14548,336348329335315395) :=
  advance (k:=256) stage56064 (by decide +kernel)

private theorem stage56576 : state 56576 = (14601,336295690766279246) :=
  advance (k:=256) stage56320 (by decide +kernel)

private theorem stage56832 : state 56832 = (14659,336238369856383338) :=
  advance (k:=256) stage56576 (by decide +kernel)

private theorem stage57088 : state 57088 = (14721,336177391044227364) :=
  advance (k:=256) stage56832 (by decide +kernel)

private theorem stage57344 : state 57344 = (14782,336117665057990539) :=
  advance (k:=256) stage57088 (by decide +kernel)

private theorem stage57600 : state 57600 = (14843,336058202206761975) :=
  advance (k:=256) stage57344 (by decide +kernel)

private theorem stage57856 : state 57856 = (14907,335996112162498999) :=
  advance (k:=256) stage57600 (by decide +kernel)

private theorem stage58112 : state 58112 = (14967,335938183101189952) :=
  advance (k:=256) stage57856 (by decide +kernel)

private theorem stage58368 : state 58368 = (15023,335884354259310481) :=
  advance (k:=256) stage58112 (by decide +kernel)

private theorem stage58624 : state 58624 = (15082,335827895359313694) :=
  advance (k:=256) stage58368 (by decide +kernel)

private theorem stage58880 : state 58880 = (15145,335767876843313682) :=
  advance (k:=256) stage58624 (by decide +kernel)

private theorem stage59136 : state 59136 = (15210,335706238824456194) :=
  advance (k:=256) stage58880 (by decide +kernel)

private theorem stage59392 : state 59392 = (15267,335652424361836269) :=
  advance (k:=256) stage59136 (by decide +kernel)

private theorem stage59648 : state 59648 = (15324,335598865605245635) :=
  advance (k:=256) stage59392 (by decide +kernel)

private theorem stage59904 : state 59904 = (15389,335538057972447012) :=
  advance (k:=256) stage59648 (by decide +kernel)

private theorem stage60160 : state 60160 = (15437,335493349788566254) :=
  advance (k:=256) stage59904 (by decide +kernel)

private theorem stage60416 : state 60416 = (15504,335431220760300835) :=
  advance (k:=256) stage60160 (by decide +kernel)

private theorem stage60672 : state 60672 = (15566,335373988978196936) :=
  advance (k:=256) stage60416 (by decide +kernel)

private theorem stage60928 : state 60928 = (15632,335313329063365771) :=
  advance (k:=256) stage60672 (by decide +kernel)

private theorem stage61184 : state 61184 = (15686,335263913864684451) :=
  advance (k:=256) stage60928 (by decide +kernel)

private theorem stage61440 : state 61440 = (15747,335208329332014375) :=
  advance (k:=256) stage61184 (by decide +kernel)

private theorem stage61696 : state 61696 = (15795,335164781797513054) :=
  advance (k:=256) stage61440 (by decide +kernel)

private theorem stage61952 : state 61952 = (15853,335112385601636274) :=
  advance (k:=256) stage61696 (by decide +kernel)

private theorem stage62208 : state 62208 = (15919,335053020022953779) :=
  advance (k:=256) stage61952 (by decide +kernel)

private theorem stage62464 : state 62464 = (15971,335006451163787926) :=
  advance (k:=256) stage62208 (by decide +kernel)

private theorem stage62720 : state 62720 = (16035,334949350006204458) :=
  advance (k:=256) stage62464 (by decide +kernel)

private theorem stage62976 : state 62976 = (16094,334896951881013401) :=
  advance (k:=256) stage62720 (by decide +kernel)

private theorem stage63232 : state 63232 = (16154,334843888471159028) :=
  advance (k:=256) stage62976 (by decide +kernel)

private theorem stage63488 : state 63488 = (16214,334791042941711232) :=
  advance (k:=256) stage63232 (by decide +kernel)

private theorem stage63744 : state 63744 = (16270,334741925346547227) :=
  advance (k:=256) stage63488 (by decide +kernel)

private theorem stage64000 : state 64000 = (16338,334682537682307917) :=
  advance (k:=256) stage63744 (by decide +kernel)

private theorem stage64256 : state 64256 = (16392,334635564978824485) :=
  advance (k:=256) stage64000 (by decide +kernel)

private theorem stage64512 : state 64512 = (16453,334582725709112751) :=
  advance (k:=256) stage64256 (by decide +kernel)

private theorem stage64768 : state 64768 = (16511,334532687901730146) :=
  advance (k:=256) stage64512 (by decide +kernel)

private theorem stage65024 : state 65024 = (16575,334477712142839308) :=
  advance (k:=256) stage64768 (by decide +kernel)

private theorem stage65280 : state 65280 = (16640,334422098757513001) :=
  advance (k:=256) stage65024 (by decide +kernel)

private theorem stage65536 : state 65536 = (16704,334367568877037362) :=
  advance (k:=256) stage65280 (by decide +kernel)

private theorem stage65792 : state 65792 = (16767,334314107300279074) :=
  advance (k:=256) stage65536 (by decide +kernel)

private theorem stage66048 : state 66048 = (16818,334270998404247054) :=
  advance (k:=256) stage65792 (by decide +kernel)

private theorem stage66304 : state 66304 = (16881,334217964104507335) :=
  advance (k:=256) stage66048 (by decide +kernel)

private theorem stage66560 : state 66560 = (16944,334165146737564419) :=
  advance (k:=256) stage66304 (by decide +kernel)

private theorem stage66816 : state 66816 = (16997,334120888987423831) :=
  advance (k:=256) stage66560 (by decide +kernel)

private theorem stage67072 : state 67072 = (17055,334072652340451941) :=
  advance (k:=256) stage66816 (by decide +kernel)

private theorem stage67328 : state 67328 = (17109,334027914666373706) :=
  advance (k:=256) stage67072 (by decide +kernel)

private theorem stage67584 : state 67584 = (17170,333977577004731467) :=
  advance (k:=256) stage67328 (by decide +kernel)

private theorem stage67840 : state 67840 = (17225,333932356480112395) :=
  advance (k:=256) stage67584 (by decide +kernel)

private theorem stage68096 : state 68096 = (17288,333880782206903384) :=
  advance (k:=256) stage67840 (by decide +kernel)

private theorem stage68352 : state 68352 = (17344,333835107171499455) :=
  advance (k:=256) stage68096 (by decide +kernel)

private theorem stage68608 : state 68608 = (17404,333786367305655039) :=
  advance (k:=256) stage68352 (by decide +kernel)

private theorem stage68864 : state 68864 = (17463,333738621327464884) :=
  advance (k:=256) stage68608 (by decide +kernel)

private theorem stage69120 : state 69120 = (17516,333695904287027505) :=
  advance (k:=256) stage68864 (by decide +kernel)

private theorem stage69376 : state 69376 = (17577,333646907140604106) :=
  advance (k:=256) stage69120 (by decide +kernel)

private theorem stage69632 : state 69632 = (17629,333605308463399580) :=
  advance (k:=256) stage69376 (by decide +kernel)

private theorem stage69888 : state 69888 = (17696,333551910704238092) :=
  advance (k:=256) stage69632 (by decide +kernel)

private theorem stage70144 : state 70144 = (17761,333500305468211085) :=
  advance (k:=256) stage69888 (by decide +kernel)

private theorem stage70400 : state 70400 = (17821,333452857094490694) :=
  advance (k:=256) stage70144 (by decide +kernel)

private theorem stage70656 : state 70656 = (17876,333409521717227740) :=
  advance (k:=256) stage70400 (by decide +kernel)

private theorem stage70912 : state 70912 = (17945,333355357928741088) :=
  advance (k:=256) stage70656 (by decide +kernel)

theorem certified_odd_sieve : state 71063 = (17973,333333442448086538) :=
  advance (k:=151) stage70912 (by decide +kernel)

end InertOddSieve

namespace CubeCounts
open OMA.S_oeis_a123365

/-- An odd composite solution with only primes congruent to 2 modulo 3
would have at least 17,974 distinct prime factors. -/
theorem inert_odd_support_17974 {n : ℕ} (hn : 1<n) (odd : Odd n)
    (inert : ∀ p∈n.primeFactors, p%3=2) (hit : 3*cubes n=n+2) :
    17974 ≤ n.primeFactors.card :=
  InertOddSieve.odd_support_from_state (by decide) InertOddSieve.certified_odd_sieve
    (by decide +kernel) hn odd inert hit

end CubeCounts

#print axioms InertOddSieve.certified_odd_sieve
#print axioms CubeCounts.inert_odd_support_17974
