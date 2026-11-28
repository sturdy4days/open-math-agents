import CubeCounts
import Mathlib.Data.Nat.Prime.Factorial

/-!
The local cube proportions at inert primes give a lower bound
q²/(q²+q+1). This certificate checks a product over 22,384 candidates
covering the odd inert primes below 542063. For an odd modulus with only
inert prime factors, scaling by n bounds 3C(n) strictly above n+2 under
the theorem’s support hypothesis.
-/

namespace SharpOddSieve

def wheel : ℕ := 5288466848101959839918945547102028321793170651784319188567617728148566328824396484861245008092304604432502852011616970944236712998965578922976926950903943442150218941663031672796340815498578681035812792854237424194169636710372371429686280435869340940595449200949296217005599006643251024181669403586976230

private theorem wheel_factor : wheel ∣ Nat.factorial 737 := by decide +kernel

/-- Every prime in the residue class 5 modulo 6 survives this test. -/
def keep (p : ℕ) : Bool := if p≤737 then decide p.Prime else decide (p.Coprime wheel)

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
  if keep p then (s.1+1,(s.2*p^2)/(p^2+p+1)) else s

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

end SharpOddSieve

namespace SharpOddSieve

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

def rate (p : ℕ) : ℚ := (p:ℚ)^2 / ((p:ℚ)^2+p+1)

private theorem rate_nonneg (p : ℕ) : 0≤rate p := by unfold rate; positivity

private theorem rate_mono {p q : ℕ} (_hp : 0<p) (h : p≤q) : rate p ≤ rate q := by
  unfold rate
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have le : (p:ℚ)≤q := by exact_mod_cast h
  nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0≤(p:ℚ)*q+p+q by positivity)]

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
      have rd := Nat.div_mul_le_self ((state i).2*p^2) (p^2+p+1)
      have estimate : ((((state i).2*p^2)/(p^2+p+1) : ℕ) : ℚ) ≤ (state i).2*rate p := by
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
    linarith [show 0≤(sample b:ℚ) by positivity]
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
    (verified : state b=(K,low)) (ineq : 1000000*scale + scale < 3000000*low)
    (hn : 1<n) (odd : Odd n) (inert : ∀ p∈n.primeFactors,p%3=2)
    (hit : 3*OMA.S_oeis_a123365.cubes n=n+2) : K<n.primeFactors.card := by
  by_contra! small
  have inv := state_safe b
  rw [verified] at inv
  have primeOdd (p : ℕ) (hp : p∈n.primeFactors) : p.Prime ∧ p%6=5 := by
    have pri := Nat.prime_of_mem_primeFactors hp
    refine ⟨pri,?_⟩
    have two : p≠2 := by
      rintro rfl
      obtain ⟨k,hk⟩ := odd
      have dvd := Nat.dvd_of_mem_primeFactors hp
      omega
    have mod := pri.eq_two_or_odd.resolve_left two
    have im := inert p hp
    omega
  have compare := top_product hb n.primeFactors primeOdd (by simpa only [← inv.1] using small)
  have scalarPos : (0:ℚ)<scale := by decide +kernel
  have lbScaled : ((scale:ℚ)*1000001)/3000000 < scale*∏ p∈n.primeFactors,rate p := by
    have v : (1000000:ℚ)*scale+scale<3000000*low := by exact_mod_cast ineq
    calc
      _ < (low:ℚ) := by linarith
      _ ≤ _ := inv.2.trans (mul_le_mul_of_nonneg_left compare scalarPos.le)
  have lower : (1000001:ℚ)/3000000 < ∏ p∈n.primeFactors,rate p := by
    apply lt_of_mul_lt_mul_left (a:=(scale:ℚ)) _ scalarPos.le
    linarith
  have count := CubeCounts.inert_support_lower hn inert hit
  have lots : 5^11 ≤ n := by
    calc
      (5:ℕ)^11 ≤ 5^n.primeFactors.card := Nat.pow_le_pow_right (by decide) count
      _ ≤ ∏ p∈n.primeFactors,p := by
        simpa using Finset.prod_le_prod (s:=n.primeFactors) (f:=fun _ => (5:ℕ)) (g:=id)
          (fun _ _ => Nat.zero_le _) (fun p hp => by have := (primeOdd p hp).2; dsimp; omega)
      _ ≤ n := Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd n)
  have pos : 0<n := by omega
  have cubesProdNat := Nat.multiplicative_factorization OMA.S_oeis_a123365.cubes
    (fun x y => @CubeCounts.cubes_mul x y) CubeCounts.cubes_one pos.ne'
  have cubesProd : (OMA.S_oeis_a123365.cubes n:ℚ) =
      ∏ q∈n.primeFactors,(OMA.S_oeis_a123365.cubes (q^(n.factorization q)):ℚ) := by exact_mod_cast cubesProdNat
  have nProd : (n:ℚ) = ∏ q∈n.primeFactors,(q:ℚ)^(n.factorization q) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization pos.ne'
  have countBound : (n:ℚ) * (1000001/3000000) < OMA.S_oeis_a123365.cubes n := calc
    _ < (n:ℚ) * (∏ p∈n.primeFactors,rate p) := mul_lt_mul_of_pos_left lower (by positivity)
    _ = ∏ p∈n.primeFactors,(p:ℚ)^(n.factorization p)*rate p := by
      rw [Finset.prod_mul_distrib, ← nProd]
    _ ≤ _ := by
      rw [cubesProd]
      apply Finset.prod_le_prod (fun p _ => mul_nonneg (by positivity) (rate_nonneg p))
      intro p hp
      unfold rate
      rw [← mul_div_assoc, div_le_iff₀ (by positivity), ← pow_add, mul_comm (OMA.S_oeis_a123365.cubes _ : ℚ)]
      exact_mod_cast CubeCounts.inert_density_nat (Nat.prime_of_mem_primeFactors hp) (inert p hp) _
  have hh : (3:ℚ)*(OMA.S_oeis_a123365.cubes n)=n+2 := by exact_mod_cast hit
  have sizeLarge : 2000000 < n := by omega
  have hl : (2000000:ℚ)<n := by exact_mod_cast sizeLarge
  linarith

end SharpOddSieve

namespace SharpOddSieve

private theorem start : state 0 = (0,1000000000000000000) := rfl

private theorem stage256 : state 256 = (124,446707521106913161) :=
  advance (k:=256) start (by decide +kernel)

private theorem stage512 : state 512 = (224,427068395238085907) :=
  advance (k:=256) stage256 (by decide +kernel)

private theorem stage768 : state 768 = (314,417063941937584759) :=
  advance (k:=256) stage512 (by decide +kernel)

private theorem stage1024 : state 1024 = (406,409939541641681538) :=
  advance (k:=256) stage768 (by decide +kernel)

private theorem stage1280 : state 1280 = (493,404805796395648941) :=
  advance (k:=256) stage1024 (by decide +kernel)

private theorem stage1536 : state 1536 = (572,401020178469310093) :=
  advance (k:=256) stage1280 (by decide +kernel)

private theorem stage1792 : state 1792 = (661,397445839285618756) :=
  advance (k:=256) stage1536 (by decide +kernel)

private theorem stage2048 : state 2048 = (743,394637311790604407) :=
  advance (k:=256) stage1792 (by decide +kernel)

private theorem stage2304 : state 2304 = (823,392225999982028624) :=
  advance (k:=256) stage2048 (by decide +kernel)

private theorem stage2560 : state 2560 = (906,390000800482805636) :=
  advance (k:=256) stage2304 (by decide +kernel)

private theorem stage2816 : state 2816 = (985,388091718488161587) :=
  advance (k:=256) stage2560 (by decide +kernel)

private theorem stage3072 : state 3072 = (1059,386469832044725497) :=
  advance (k:=256) stage2816 (by decide +kernel)

private theorem stage3328 : state 3328 = (1132,385003973449153454) :=
  advance (k:=256) stage3072 (by decide +kernel)

private theorem stage3584 : state 3584 = (1211,383538579450294468) :=
  advance (k:=256) stage3328 (by decide +kernel)

private theorem stage3840 : state 3840 = (1296,382079267725393853) :=
  advance (k:=256) stage3584 (by decide +kernel)

private theorem stage4096 : state 4096 = (1371,380876327516147689) :=
  advance (k:=256) stage3840 (by decide +kernel)

private theorem stage4352 : state 4352 = (1440,379840538812834052) :=
  advance (k:=256) stage4096 (by decide +kernel)

private theorem stage4608 : state 4608 = (1521,378694832481891603) :=
  advance (k:=256) stage4352 (by decide +kernel)

private theorem stage4864 : state 4864 = (1595,377708361622268709) :=
  advance (k:=256) stage4608 (by decide +kernel)

private theorem stage5120 : state 5120 = (1665,376825457262645952) :=
  advance (k:=256) stage4864 (by decide +kernel)

private theorem stage5376 : state 5376 = (1739,375941229769831840) :=
  advance (k:=256) stage5120 (by decide +kernel)

private theorem stage5632 : state 5632 = (1821,375008700336164368) :=
  advance (k:=256) stage5376 (by decide +kernel)

private theorem stage5888 : state 5888 = (1896,374196203348584742) :=
  advance (k:=256) stage5632 (by decide +kernel)

private theorem stage6144 : state 6144 = (1968,373451435007763920) :=
  advance (k:=256) stage5888 (by decide +kernel)

private theorem stage6400 : state 6400 = (2034,372797332504395789) :=
  advance (k:=256) stage6144 (by decide +kernel)

private theorem stage6656 : state 6656 = (2108,372094011157692857) :=
  advance (k:=256) stage6400 (by decide +kernel)

private theorem stage6912 : state 6912 = (2173,371500365189361656) :=
  advance (k:=256) stage6656 (by decide +kernel)

private theorem stage7168 : state 7168 = (2254,370787958361607207) :=
  advance (k:=256) stage6912 (by decide +kernel)

private theorem stage7424 : state 7424 = (2324,370195936765608616) :=
  advance (k:=256) stage7168 (by decide +kernel)

private theorem stage7680 : state 7680 = (2397,369599697808388150) :=
  advance (k:=256) stage7424 (by decide +kernel)

private theorem stage7936 : state 7936 = (2466,369055968472130937) :=
  advance (k:=256) stage7680 (by decide +kernel)

private theorem stage8192 : state 8192 = (2537,368514696236611909) :=
  advance (k:=256) stage7936 (by decide +kernel)

private theorem stage8448 : state 8448 = (2608,367990644972700642) :=
  advance (k:=256) stage8192 (by decide +kernel)

private theorem stage8704 : state 8704 = (2679,367483203046507810) :=
  advance (k:=256) stage8448 (by decide +kernel)

private theorem stage8960 : state 8960 = (2749,366997979690174383) :=
  advance (k:=256) stage8704 (by decide +kernel)

private theorem stage9216 : state 9216 = (2817,366540274573987439) :=
  advance (k:=256) stage8960 (by decide +kernel)

private theorem stage9472 : state 9472 = (2889,366069497695614230) :=
  advance (k:=256) stage9216 (by decide +kernel)

private theorem stage9728 : state 9728 = (2966,365580136194913784) :=
  advance (k:=256) stage9472 (by decide +kernel)

private theorem stage9984 : state 9984 = (3036,365147612547138229) :=
  advance (k:=256) stage9728 (by decide +kernel)

private theorem stage10240 : state 10240 = (3102,364750270433058221) :=
  advance (k:=256) stage9984 (by decide +kernel)

private theorem stage10496 : state 10496 = (3172,364339996209166151) :=
  advance (k:=256) stage10240 (by decide +kernel)

private theorem stage10752 : state 10752 = (3239,363957192172915590) :=
  advance (k:=256) stage10496 (by decide +kernel)

private theorem stage11008 : state 11008 = (3308,363572908575022336) :=
  advance (k:=256) stage10752 (by decide +kernel)

private theorem stage11264 : state 11264 = (3384,363159801138227250) :=
  advance (k:=256) stage11008 (by decide +kernel)

private theorem stage11520 : state 11520 = (3449,362814527707162217) :=
  advance (k:=256) stage11264 (by decide +kernel)

private theorem stage11776 : state 11776 = (3520,362445991055055272) :=
  advance (k:=256) stage11520 (by decide +kernel)

private theorem stage12032 : state 12032 = (3589,362096182042280115) :=
  advance (k:=256) stage11776 (by decide +kernel)

private theorem stage12288 : state 12288 = (3656,361764050917277288) :=
  advance (k:=256) stage12032 (by decide +kernel)

private theorem stage12544 : state 12544 = (3721,361448536974567960) :=
  advance (k:=256) stage12288 (by decide +kernel)

private theorem stage12800 : state 12800 = (3791,361115658355088985) :=
  advance (k:=256) stage12544 (by decide +kernel)

private theorem stage13056 : state 13056 = (3860,360794373296739403) :=
  advance (k:=256) stage12800 (by decide +kernel)

private theorem stage13312 : state 13312 = (3929,360479875906564096) :=
  advance (k:=256) stage13056 (by decide +kernel)

private theorem stage13568 : state 13568 = (4001,360158194271979920) :=
  advance (k:=256) stage13312 (by decide +kernel)

private theorem stage13824 : state 13824 = (4068,359864744870204021) :=
  advance (k:=256) stage13568 (by decide +kernel)

private theorem stage14080 : state 14080 = (4136,359572805706144497) :=
  advance (k:=256) stage13824 (by decide +kernel)

private theorem stage14336 : state 14336 = (4201,359298734657973065) :=
  advance (k:=256) stage14080 (by decide +kernel)

private theorem stage14592 : state 14592 = (4267,359025646984051024) :=
  advance (k:=256) stage14336 (by decide +kernel)

private theorem stage14848 : state 14848 = (4332,358761493680587790) :=
  advance (k:=256) stage14592 (by decide +kernel)

private theorem stage15104 : state 15104 = (4401,358486046286915254) :=
  advance (k:=256) stage14848 (by decide +kernel)

private theorem stage15360 : state 15360 = (4465,358235012496300076) :=
  advance (k:=256) stage15104 (by decide +kernel)

private theorem stage15616 : state 15616 = (4535,357965242608761327) :=
  advance (k:=256) stage15360 (by decide +kernel)

private theorem stage15872 : state 15872 = (4601,357715326818737129) :=
  advance (k:=256) stage15616 (by decide +kernel)

private theorem stage16128 : state 16128 = (4666,357473139514336149) :=
  advance (k:=256) stage15872 (by decide +kernel)

private theorem stage16384 : state 16384 = (4728,357245863913337356) :=
  advance (k:=256) stage16128 (by decide +kernel)

private theorem stage16640 : state 16640 = (4801,356982656706705020) :=
  advance (k:=256) stage16384 (by decide +kernel)

private theorem stage16896 : state 16896 = (4863,356762837710350658) :=
  advance (k:=256) stage16640 (by decide +kernel)

private theorem stage17152 : state 17152 = (4934,356514779832287195) :=
  advance (k:=256) stage16896 (by decide +kernel)

private theorem stage17408 : state 17408 = (4993,356312023348760570) :=
  advance (k:=256) stage17152 (by decide +kernel)

private theorem stage17664 : state 17664 = (5060,356085101665115421) :=
  advance (k:=256) stage17408 (by decide +kernel)

private theorem stage17920 : state 17920 = (5124,355871642554700882) :=
  advance (k:=256) stage17664 (by decide +kernel)

private theorem stage18176 : state 18176 = (5191,355651625283726824) :=
  advance (k:=256) stage17920 (by decide +kernel)

private theorem stage18432 : state 18432 = (5252,355454023440178361) :=
  advance (k:=256) stage18176 (by decide +kernel)

private theorem stage18688 : state 18688 = (5326,355217931147395165) :=
  advance (k:=256) stage18432 (by decide +kernel)

private theorem stage18944 : state 18944 = (5393,355007182940887868) :=
  advance (k:=256) stage18688 (by decide +kernel)

private theorem stage19200 : state 19200 = (5459,354802440171842643) :=
  advance (k:=256) stage18944 (by decide +kernel)

private theorem stage19456 : state 19456 = (5527,354594409210857345) :=
  advance (k:=256) stage19200 (by decide +kernel)

private theorem stage19712 : state 19712 = (5595,354389231753814527) :=
  advance (k:=256) stage19456 (by decide +kernel)

private theorem stage19968 : state 19968 = (5657,354204728028677993) :=
  advance (k:=256) stage19712 (by decide +kernel)

private theorem stage20224 : state 20224 = (5725,354005104610635206) :=
  advance (k:=256) stage19968 (by decide +kernel)

private theorem stage20480 : state 20480 = (5800,353787696591120103) :=
  advance (k:=256) stage20224 (by decide +kernel)

private theorem stage20736 : state 20736 = (5866,353598906939401137) :=
  advance (k:=256) stage20480 (by decide +kernel)

private theorem stage20992 : state 20992 = (5931,353415381715900087) :=
  advance (k:=256) stage20736 (by decide +kernel)

private theorem stage21248 : state 21248 = (5988,353256473365771743) :=
  advance (k:=256) stage20992 (by decide +kernel)

private theorem stage21504 : state 21504 = (6064,353047236881318789) :=
  advance (k:=256) stage21248 (by decide +kernel)

private theorem stage21760 : state 21760 = (6130,352867787908498660) :=
  advance (k:=256) stage21504 (by decide +kernel)

private theorem stage22016 : state 22016 = (6188,352712047804102516) :=
  advance (k:=256) stage21760 (by decide +kernel)

private theorem stage22272 : state 22272 = (6254,352536965605396681) :=
  advance (k:=256) stage22016 (by decide +kernel)

private theorem stage22528 : state 22528 = (6321,352361267865982708) :=
  advance (k:=256) stage22272 (by decide +kernel)

private theorem stage22784 : state 22784 = (6387,352190229227789491) :=
  advance (k:=256) stage22528 (by decide +kernel)

private theorem stage23040 : state 23040 = (6461,352000727122484165) :=
  advance (k:=256) stage22784 (by decide +kernel)

private theorem stage23296 : state 23296 = (6524,351841247703328185) :=
  advance (k:=256) stage23040 (by decide +kernel)

private theorem stage23552 : state 23552 = (6587,351683588547803258) :=
  advance (k:=256) stage23296 (by decide +kernel)

private theorem stage23808 : state 23808 = (6656,351512828383369571) :=
  advance (k:=256) stage23552 (by decide +kernel)

private theorem stage24064 : state 24064 = (6708,351385565922580051) :=
  advance (k:=256) stage23808 (by decide +kernel)

private theorem stage24320 : state 24320 = (6773,351228220555976304) :=
  advance (k:=256) stage24064 (by decide +kernel)

private theorem stage24576 : state 24576 = (6840,351067843174356973) :=
  advance (k:=256) stage24320 (by decide +kernel)

private theorem stage24832 : state 24832 = (6892,350944734918479000) :=
  advance (k:=256) stage24576 (by decide +kernel)

private theorem stage25088 : state 25088 = (6966,350771348534995429) :=
  advance (k:=256) stage24832 (by decide +kernel)

private theorem stage25344 : state 25344 = (7032,350618381931992046) :=
  advance (k:=256) stage25088 (by decide +kernel)

private theorem stage25600 : state 25600 = (7099,350464667515491182) :=
  advance (k:=256) stage25344 (by decide +kernel)

private theorem stage25856 : state 25856 = (7160,350326220442408195) :=
  advance (k:=256) stage25600 (by decide +kernel)

private theorem stage26112 : state 26112 = (7220,350191403190583071) :=
  advance (k:=256) stage25856 (by decide +kernel)

private theorem stage26368 : state 26368 = (7283,350051268051437456) :=
  advance (k:=256) stage26112 (by decide +kernel)

private theorem stage26624 : state 26624 = (7351,349901599719545864) :=
  advance (k:=256) stage26368 (by decide +kernel)

private theorem stage26880 : state 26880 = (7413,349766461244799572) :=
  advance (k:=256) stage26624 (by decide +kernel)

private theorem stage27136 : state 27136 = (7480,349621875306597416) :=
  advance (k:=256) stage26880 (by decide +kernel)

private theorem stage27392 : state 27392 = (7546,349480872950283218) :=
  advance (k:=256) stage27136 (by decide +kernel)

private theorem stage27648 : state 27648 = (7601,349364511234863895) :=
  advance (k:=256) stage27392 (by decide +kernel)

private theorem stage27904 : state 27904 = (7664,349232528020821515) :=
  advance (k:=256) stage27648 (by decide +kernel)

private theorem stage28160 : state 28160 = (7723,349110034724859128) :=
  advance (k:=256) stage27904 (by decide +kernel)

private theorem stage28416 : state 28416 = (7793,348966098489645365) :=
  advance (k:=256) stage28160 (by decide +kernel)

private theorem stage28672 : state 28672 = (7859,348831665914173615) :=
  advance (k:=256) stage28416 (by decide +kernel)

private theorem stage28928 : state 28928 = (7926,348696426096692262) :=
  advance (k:=256) stage28672 (by decide +kernel)

private theorem stage29184 : state 29184 = (7994,348560433858970371) :=
  advance (k:=256) stage28928 (by decide +kernel)

private theorem stage29440 : state 29440 = (8058,348433689971982013) :=
  advance (k:=256) stage29184 (by decide +kernel)

private theorem stage29696 : state 29696 = (8113,348325672177101917) :=
  advance (k:=256) stage29440 (by decide +kernel)

private theorem stage29952 : state 29952 = (8180,348195303646070629) :=
  advance (k:=256) stage29696 (by decide +kernel)

private theorem stage30208 : state 30208 = (8242,348075648794924631) :=
  advance (k:=256) stage29952 (by decide +kernel)

private theorem stage30464 : state 30464 = (8309,347947565539067738) :=
  advance (k:=256) stage30208 (by decide +kernel)

private theorem stage30720 : state 30720 = (8372,347828146679263132) :=
  advance (k:=256) stage30464 (by decide +kernel)

private theorem stage30976 : state 30976 = (8440,347700415920962547) :=
  advance (k:=256) stage30720 (by decide +kernel)

private theorem stage31232 : state 31232 = (8504,347581216530917752) :=
  advance (k:=256) stage30976 (by decide +kernel)

private theorem stage31488 : state 31488 = (8559,347479655895719278) :=
  advance (k:=256) stage31232 (by decide +kernel)

private theorem stage31744 : state 31744 = (8614,347378910232557397) :=
  advance (k:=256) stage31488 (by decide +kernel)

private theorem stage32000 : state 32000 = (8676,347266300104312363) :=
  advance (k:=256) stage31744 (by decide +kernel)

private theorem stage32256 : state 32256 = (8737,347156411869642613) :=
  advance (k:=256) stage32000 (by decide +kernel)

private theorem stage32512 : state 32512 = (8796,347050985563391824) :=
  advance (k:=256) stage32256 (by decide +kernel)

private theorem stage32768 : state 32768 = (8855,346946412213165912) :=
  advance (k:=256) stage32512 (by decide +kernel)

private theorem stage33024 : state 33024 = (8918,346835674155902073) :=
  advance (k:=256) stage32768 (by decide +kernel)

private theorem stage33280 : state 33280 = (8982,346724093119963073) :=
  advance (k:=256) stage33024 (by decide +kernel)

private theorem stage33536 : state 33536 = (9043,346618582250649426) :=
  advance (k:=256) stage33280 (by decide +kernel)

private theorem stage33792 : state 33792 = (9107,346508738427497230) :=
  advance (k:=256) stage33536 (by decide +kernel)

private theorem stage34048 : state 34048 = (9170,346401470006874885) :=
  advance (k:=256) stage33792 (by decide +kernel)

private theorem stage34304 : state 34304 = (9236,346289973987908154) :=
  advance (k:=256) stage34048 (by decide +kernel)

private theorem stage34560 : state 34560 = (9303,346177667828724075) :=
  advance (k:=256) stage34304 (by decide +kernel)

private theorem stage34816 : state 34816 = (9369,346067902256114480) :=
  advance (k:=256) stage34560 (by decide +kernel)

private theorem stage35072 : state 35072 = (9435,345958987282729974) :=
  advance (k:=256) stage34816 (by decide +kernel)

private theorem stage35328 : state 35328 = (9503,345847610616379853) :=
  advance (k:=256) stage35072 (by decide +kernel)

private theorem stage35584 : state 35584 = (9562,345751716898288008) :=
  advance (k:=256) stage35328 (by decide +kernel)

private theorem stage35840 : state 35840 = (9621,345656515952280721) :=
  advance (k:=256) stage35584 (by decide +kernel)

private theorem stage36096 : state 36096 = (9678,345565206917529074) :=
  advance (k:=256) stage35840 (by decide +kernel)

private theorem stage36352 : state 36352 = (9745,345458714493048060) :=
  advance (k:=256) stage36096 (by decide +kernel)

private theorem stage36608 : state 36608 = (9805,345364040670007290) :=
  advance (k:=256) stage36352 (by decide +kernel)

private theorem stage36864 : state 36864 = (9868,345265321770816285) :=
  advance (k:=256) stage36608 (by decide +kernel)

private theorem stage37120 : state 37120 = (9932,345165778715257569) :=
  advance (k:=256) stage36864 (by decide +kernel)

private theorem stage37376 : state 37376 = (9995,345068458082487055) :=
  advance (k:=256) stage37120 (by decide +kernel)

private theorem stage37632 : state 37632 = (10062,344965731898059310) :=
  advance (k:=256) stage37376 (by decide +kernel)

private theorem stage37888 : state 37888 = (10127,344866787459727954) :=
  advance (k:=256) stage37632 (by decide +kernel)

private theorem stage38144 : state 38144 = (10191,344770028283038561) :=
  advance (k:=256) stage37888 (by decide +kernel)

private theorem stage38400 : state 38400 = (10261,344664936469847362) :=
  advance (k:=256) stage38144 (by decide +kernel)

private theorem stage38656 : state 38656 = (10316,344582952298709053) :=
  advance (k:=256) stage38400 (by decide +kernel)

private theorem stage38912 : state 38912 = (10370,344502995031495075) :=
  advance (k:=256) stage38656 (by decide +kernel)

private theorem stage39168 : state 39168 = (10437,344404494561220194) :=
  advance (k:=256) stage38912 (by decide +kernel)

private theorem stage39424 : state 39424 = (10495,344319802071419950) :=
  advance (k:=256) stage39168 (by decide +kernel)

private theorem stage39680 : state 39680 = (10553,344235661575202604) :=
  advance (k:=256) stage39424 (by decide +kernel)

private theorem stage39936 : state 39936 = (10618,344141993242790591) :=
  advance (k:=256) stage39680 (by decide +kernel)

private theorem stage40192 : state 40192 = (10684,344047515249900898) :=
  advance (k:=256) stage39936 (by decide +kernel)

private theorem stage40448 : state 40448 = (10748,343956509915685805) :=
  advance (k:=256) stage40192 (by decide +kernel)

private theorem stage40704 : state 40704 = (10806,343874572872930463) :=
  advance (k:=256) stage40448 (by decide +kernel)

private theorem stage40960 : state 40960 = (10870,343784760370799273) :=
  advance (k:=256) stage40704 (by decide +kernel)

private theorem stage41216 : state 41216 = (10926,343706686169805633) :=
  advance (k:=256) stage40960 (by decide +kernel)

private theorem stage41472 : state 41472 = (10995,343611086849288755) :=
  advance (k:=256) stage41216 (by decide +kernel)

private theorem stage41728 : state 41728 = (11063,343517494169992066) :=
  advance (k:=256) stage41472 (by decide +kernel)

private theorem stage41984 : state 41984 = (11131,343424493387180567) :=
  advance (k:=256) stage41728 (by decide +kernel)

private theorem stage42240 : state 42240 = (11186,343349764387424070) :=
  advance (k:=256) stage41984 (by decide +kernel)

private theorem stage42496 : state 42496 = (11241,343275468485768945) :=
  advance (k:=256) stage42240 (by decide +kernel)

private theorem stage42752 : state 42752 = (11308,343185537637198116) :=
  advance (k:=256) stage42496 (by decide +kernel)

private theorem stage43008 : state 43008 = (11364,343110858593710542) :=
  advance (k:=256) stage42752 (by decide +kernel)

private theorem stage43264 : state 43264 = (11430,343023354186974981) :=
  advance (k:=256) stage43008 (by decide +kernel)

private theorem stage43520 : state 43520 = (11494,342939051150621735) :=
  advance (k:=256) stage43264 (by decide +kernel)

private theorem stage43776 : state 43776 = (11552,342863123123102767) :=
  advance (k:=256) stage43520 (by decide +kernel)

private theorem stage44032 : state 44032 = (11615,342781155919550628) :=
  advance (k:=256) stage43776 (by decide +kernel)

private theorem stage44288 : state 44288 = (11668,342712608190843534) :=
  advance (k:=256) stage44032 (by decide +kernel)

private theorem stage44544 : state 44544 = (11730,342632875594915645) :=
  advance (k:=256) stage44288 (by decide +kernel)

private theorem stage44800 : state 44800 = (11796,342548493267780991) :=
  advance (k:=256) stage44544 (by decide +kernel)

private theorem stage45056 : state 45056 = (11859,342468440737218376) :=
  advance (k:=256) stage44800 (by decide +kernel)

private theorem stage45312 : state 45312 = (11919,342392643646941335) :=
  advance (k:=256) stage45056 (by decide +kernel)

private theorem stage45568 : state 45568 = (11977,342319812492390064) :=
  advance (k:=256) stage45312 (by decide +kernel)

private theorem stage45824 : state 45824 = (12039,342242423838606885) :=
  advance (k:=256) stage45568 (by decide +kernel)

private theorem stage46080 : state 46080 = (12110,342154313336360003) :=
  advance (k:=256) stage45824 (by decide +kernel)

private theorem stage46336 : state 46336 = (12167,342083967495770299) :=
  advance (k:=256) stage46080 (by decide +kernel)

private theorem stage46592 : state 46592 = (12232,342004216210445637) :=
  advance (k:=256) stage46336 (by decide +kernel)

private theorem stage46848 : state 46848 = (12293,341929811232708521) :=
  advance (k:=256) stage46592 (by decide +kernel)

private theorem stage47104 : state 47104 = (12356,341853377511557584) :=
  advance (k:=256) stage46848 (by decide +kernel)

private theorem stage47360 : state 47360 = (12421,341774976920195694) :=
  advance (k:=256) stage47104 (by decide +kernel)

private theorem stage47616 : state 47616 = (12485,341698208497941956) :=
  advance (k:=256) stage47360 (by decide +kernel)

private theorem stage47872 : state 47872 = (12539,341633797691121871) :=
  advance (k:=256) stage47616 (by decide +kernel)

private theorem stage48128 : state 48128 = (12594,341568560289278816) :=
  advance (k:=256) stage47872 (by decide +kernel)

private theorem stage48384 : state 48384 = (12658,341493061267265731) :=
  advance (k:=256) stage48128 (by decide +kernel)

private theorem stage48640 : state 48640 = (12720,341420331375613927) :=
  advance (k:=256) stage48384 (by decide +kernel)

private theorem stage48896 : state 48896 = (12775,341356163141990739) :=
  advance (k:=256) stage48640 (by decide +kernel)

private theorem stage49152 : state 49152 = (12834,341287710113706837) :=
  advance (k:=256) stage48896 (by decide +kernel)

private theorem stage49408 : state 49408 = (12890,341223079782217996) :=
  advance (k:=256) stage49152 (by decide +kernel)

private theorem stage49664 : state 49664 = (12951,341153048150754084) :=
  advance (k:=256) stage49408 (by decide +kernel)

private theorem stage49920 : state 49920 = (13007,341089103407711603) :=
  advance (k:=256) stage49664 (by decide +kernel)

private theorem stage50176 : state 50176 = (13065,341023234176721697) :=
  advance (k:=256) stage49920 (by decide +kernel)

private theorem stage50432 : state 50432 = (13122,340958844495955274) :=
  advance (k:=256) stage50176 (by decide +kernel)

private theorem stage50688 : state 50688 = (13185,340888035531256800) :=
  advance (k:=256) stage50432 (by decide +kernel)

private theorem stage50944 : state 50944 = (13255,340809778356126884) :=
  advance (k:=256) stage50688 (by decide +kernel)

private theorem stage51200 : state 51200 = (13318,340739724281418413) :=
  advance (k:=256) stage50944 (by decide +kernel)

private theorem stage51456 : state 51456 = (13377,340674453287921615) :=
  advance (k:=256) stage51200 (by decide +kernel)

private theorem stage51712 : state 51712 = (13433,340612823990337571) :=
  advance (k:=256) stage51456 (by decide +kernel)

private theorem stage51968 : state 51968 = (13490,340550399980231681) :=
  advance (k:=256) stage51712 (by decide +kernel)

private theorem stage52224 : state 52224 = (13555,340479591568118277) :=
  advance (k:=256) stage51968 (by decide +kernel)

private theorem stage52480 : state 52480 = (13617,340412401472702624) :=
  advance (k:=256) stage52224 (by decide +kernel)

private theorem stage52736 : state 52736 = (13674,340350943713782399) :=
  advance (k:=256) stage52480 (by decide +kernel)

private theorem stage52992 : state 52992 = (13736,340284422101296456) :=
  advance (k:=256) stage52736 (by decide +kernel)

private theorem stage53248 : state 53248 = (13804,340211817651738756) :=
  advance (k:=256) stage52992 (by decide +kernel)

private theorem stage53504 : state 53504 = (13868,340143820604752732) :=
  advance (k:=256) stage53248 (by decide +kernel)

private theorem stage53760 : state 53760 = (13925,340083574874036890) :=
  advance (k:=256) stage53504 (by decide +kernel)

private theorem stage54016 : state 54016 = (13986,340019418403889310) :=
  advance (k:=256) stage53760 (by decide +kernel)

private theorem stage54272 : state 54272 = (14053,339949291765328066) :=
  advance (k:=256) stage54016 (by decide +kernel)

private theorem stage54528 : state 54528 = (14108,339892008615937598) :=
  advance (k:=256) stage54272 (by decide +kernel)

private theorem stage54784 : state 54784 = (14169,339828781820338881) :=
  advance (k:=256) stage54528 (by decide +kernel)

private theorem stage55040 : state 55040 = (14231,339764845794954662) :=
  advance (k:=256) stage54784 (by decide +kernel)

private theorem stage55296 : state 55296 = (14291,339703259331198396) :=
  advance (k:=256) stage55040 (by decide +kernel)

private theorem stage55552 : state 55552 = (14357,339635842644343680) :=
  advance (k:=256) stage55296 (by decide +kernel)

private theorem stage55808 : state 55808 = (14418,339573829255049303) :=
  advance (k:=256) stage55552 (by decide +kernel)

private theorem stage56064 : state 56064 = (14478,339513121214172286) :=
  advance (k:=256) stage55808 (by decide +kernel)

private theorem stage56320 : state 56320 = (14548,339442639035242637) :=
  advance (k:=256) stage56064 (by decide +kernel)

private theorem stage56576 : state 56576 = (14601,339389516206228377) :=
  advance (k:=256) stage56320 (by decide +kernel)

private theorem stage56832 : state 56832 = (14659,339331667960140008) :=
  advance (k:=256) stage56576 (by decide +kernel)

private theorem stage57088 : state 57088 = (14721,339270128160123205) :=
  advance (k:=256) stage56832 (by decide +kernel)

private theorem stage57344 : state 57344 = (14782,339209852711670397) :=
  advance (k:=256) stage57088 (by decide +kernel)

private theorem stage57600 : state 57600 = (14843,339149842818993654) :=
  advance (k:=256) stage57344 (by decide +kernel)

private theorem stage57856 : state 57856 = (14907,339087181563848095) :=
  advance (k:=256) stage57600 (by decide +kernel)

private theorem stage58112 : state 58112 = (14967,339028719571525213) :=
  advance (k:=256) stage57856 (by decide +kernel)

private theorem stage58368 : state 58368 = (15023,338974395519493387) :=
  advance (k:=256) stage58112 (by decide +kernel)

private theorem stage58624 : state 58624 = (15082,338917417213551879) :=
  advance (k:=256) stage58368 (by decide +kernel)

private theorem stage58880 : state 58880 = (15145,338856846544144595) :=
  advance (k:=256) stage58624 (by decide +kernel)

private theorem stage59136 : state 59136 = (15210,338794641472910648) :=
  advance (k:=256) stage58880 (by decide +kernel)

private theorem stage59392 : state 59392 = (15267,338740331932423486) :=
  advance (k:=256) stage59136 (by decide +kernel)

private theorem stage59648 : state 59648 = (15324,338686280450388908) :=
  advance (k:=256) stage59392 (by decide +kernel)

private theorem stage59904 : state 59904 = (15389,338624913404531178) :=
  advance (k:=256) stage59648 (by decide +kernel)

private theorem stage60160 : state 60160 = (15437,338579793917977374) :=
  advance (k:=256) stage59904 (by decide +kernel)

private theorem stage60416 : state 60416 = (15504,338517093320187501) :=
  advance (k:=256) stage60160 (by decide +kernel)

private theorem stage60672 : state 60672 = (15566,338459335021841612) :=
  advance (k:=256) stage60416 (by decide +kernel)

private theorem stage60928 : state 60928 = (15632,338398117052914931) :=
  advance (k:=256) stage60672 (by decide +kernel)

private theorem stage61184 : state 61184 = (15686,338348247248352912) :=
  advance (k:=256) stage60928 (by decide +kernel)

private theorem stage61440 : state 61440 = (15747,338292151353670702) :=
  advance (k:=256) stage61184 (by decide +kernel)

private theorem stage61696 : state 61696 = (15795,338248203194143020) :=
  advance (k:=256) stage61440 (by decide +kernel)

private theorem stage61952 : state 61952 = (15853,338195324968052701) :=
  advance (k:=256) stage61696 (by decide +kernel)

private theorem stage62208 : state 62208 = (15919,338135413242801921) :=
  advance (k:=256) stage61952 (by decide +kernel)

private theorem stage62464 : state 62464 = (15971,338088415963275532) :=
  advance (k:=256) stage62208 (by decide +kernel)

private theorem stage62720 : state 62720 = (16035,338030789491158763) :=
  advance (k:=256) stage62464 (by decide +kernel)

private theorem stage62976 : state 62976 = (16094,337977909318005012) :=
  advance (k:=256) stage62720 (by decide +kernel)

private theorem stage63232 : state 63232 = (16154,337924357739756812) :=
  advance (k:=256) stage62976 (by decide +kernel)

private theorem stage63488 : state 63488 = (16214,337871026046353427) :=
  advance (k:=256) stage63232 (by decide +kernel)

private theorem stage63744 : state 63744 = (16270,337821456583177057) :=
  advance (k:=256) stage63488 (by decide +kernel)

private theorem stage64000 : state 64000 = (16338,337761522569188550) :=
  advance (k:=256) stage63744 (by decide +kernel)

private theorem stage64256 : state 64256 = (16392,337714117730090826) :=
  advance (k:=256) stage64000 (by decide +kernel)

private theorem stage64512 : state 64512 = (16453,337660792354011301) :=
  advance (k:=256) stage64256 (by decide +kernel)

private theorem stage64768 : state 64768 = (16511,337610294212923632) :=
  advance (k:=256) stage64512 (by decide +kernel)

private theorem stage65024 : state 65024 = (16575,337554812692567558) :=
  advance (k:=256) stage64768 (by decide +kernel)

private theorem stage65280 : state 65280 = (16640,337498687679792769) :=
  advance (k:=256) stage65024 (by decide +kernel)

private theorem stage65536 : state 65536 = (16704,337443656139807464) :=
  advance (k:=256) stage65280 (by decide +kernel)

private theorem stage65792 : state 65792 = (16767,337389702731632180) :=
  advance (k:=256) stage65536 (by decide +kernel)

private theorem stage66048 : state 66048 = (16818,337346197245923876) :=
  advance (k:=256) stage65792 (by decide +kernel)

private theorem stage66304 : state 66304 = (16881,337292675045595133) :=
  advance (k:=256) stage66048 (by decide +kernel)

private theorem stage66560 : state 66560 = (16944,337239371773783697) :=
  advance (k:=256) stage66304 (by decide +kernel)

private theorem stage66816 : state 66816 = (16997,337194706864833270) :=
  advance (k:=256) stage66560 (by decide +kernel)

private theorem stage67072 : state 67072 = (17055,337146026454323704) :=
  advance (k:=256) stage66816 (by decide +kernel)

private theorem stage67328 : state 67328 = (17109,337100877206270855) :=
  advance (k:=256) stage67072 (by decide +kernel)

private theorem stage67584 : state 67584 = (17170,337050076452348963) :=
  advance (k:=256) stage67328 (by decide +kernel)

private theorem stage67840 : state 67840 = (17225,337004439911666582) :=
  advance (k:=256) stage67584 (by decide +kernel)

private theorem stage68096 : state 68096 = (17288,336952391169700515) :=
  advance (k:=256) stage67840 (by decide +kernel)

private theorem stage68352 : state 68352 = (17344,336906295936862326) :=
  advance (k:=256) stage68096 (by decide +kernel)

private theorem stage68608 : state 68608 = (17404,336857107678008628) :=
  advance (k:=256) stage68352 (by decide +kernel)

private theorem stage68864 : state 68864 = (17463,336808922450295090) :=
  advance (k:=256) stage68608 (by decide +kernel)

private theorem stage69120 : state 69120 = (17516,336765812425142261) :=
  advance (k:=256) stage68864 (by decide +kernel)

private theorem stage69376 : state 69376 = (17577,336716364518800866) :=
  advance (k:=256) stage69120 (by decide +kernel)

private theorem stage69632 : state 69632 = (17629,336674383145506982) :=
  advance (k:=256) stage69376 (by decide +kernel)

private theorem stage69888 : state 69888 = (17696,336620494142032334) :=
  advance (k:=256) stage69632 (by decide +kernel)

private theorem stage70144 : state 70144 = (17761,336568414152399085) :=
  advance (k:=256) stage69888 (by decide +kernel)

private theorem stage70400 : state 70400 = (17821,336520529267032424) :=
  advance (k:=256) stage70144 (by decide +kernel)

private theorem stage70656 : state 70656 = (17876,336476795216529741) :=
  advance (k:=256) stage70400 (by decide +kernel)

private theorem stage70912 : state 70912 = (17945,336422133136476342) :=
  advance (k:=256) stage70656 (by decide +kernel)

private theorem stage71168 : state 71168 = (17995,336382671988847901) :=
  advance (k:=256) stage70912 (by decide +kernel)

private theorem stage71424 : state 71424 = (18053,336337064162002244) :=
  advance (k:=256) stage71168 (by decide +kernel)

private theorem stage71680 : state 71680 = (18117,336286936644286470) :=
  advance (k:=256) stage71424 (by decide +kernel)

private theorem stage71936 : state 71936 = (18177,336240111955907121) :=
  advance (k:=256) stage71680 (by decide +kernel)

private theorem stage72192 : state 72192 = (18240,336191122748006983) :=
  advance (k:=256) stage71936 (by decide +kernel)

private theorem stage72448 : state 72448 = (18296,336147734120897039) :=
  advance (k:=256) stage72192 (by decide +kernel)

private theorem stage72704 : state 72704 = (18357,336100643428874828) :=
  advance (k:=256) stage72448 (by decide +kernel)

private theorem stage72960 : state 72960 = (18412,336058344788252100) :=
  advance (k:=256) stage72704 (by decide +kernel)

private theorem stage73216 : state 73216 = (18464,336018498566789206) :=
  advance (k:=256) stage72960 (by decide +kernel)

private theorem stage73472 : state 73472 = (18529,335968869907750824) :=
  advance (k:=256) stage73216 (by decide +kernel)

private theorem stage73728 : state 73728 = (18584,335927033287502564) :=
  advance (k:=256) stage73472 (by decide +kernel)

private theorem stage73984 : state 73984 = (18650,335877004388489672) :=
  advance (k:=256) stage73728 (by decide +kernel)

private theorem stage74240 : state 74240 = (18710,335831685817160066) :=
  advance (k:=256) stage73984 (by decide +kernel)

private theorem stage74496 : state 74496 = (18770,335786530134675493) :=
  advance (k:=256) stage74240 (by decide +kernel)

private theorem stage74752 : state 74752 = (18826,335744532422402522) :=
  advance (k:=256) stage74496 (by decide +kernel)

private theorem stage75008 : state 75008 = (18884,335701195092995194) :=
  advance (k:=256) stage74752 (by decide +kernel)

private theorem stage75264 : state 75264 = (18950,335652046160302883) :=
  advance (k:=256) stage75008 (by decide +kernel)

private theorem stage75520 : state 75520 = (18996,335617912697761518) :=
  advance (k:=256) stage75264 (by decide +kernel)

private theorem stage75776 : state 75776 = (19049,335578719454233612) :=
  advance (k:=256) stage75520 (by decide +kernel)

private theorem stage76032 : state 76032 = (19114,335530822690846519) :=
  advance (k:=256) stage75776 (by decide +kernel)

private theorem stage76288 : state 76288 = (19173,335487511349121052) :=
  advance (k:=256) stage76032 (by decide +kernel)

private theorem stage76544 : state 76544 = (19235,335442149978806935) :=
  advance (k:=256) stage76288 (by decide +kernel)

private theorem stage76800 : state 76800 = (19288,335403508249973038) :=
  advance (k:=256) stage76544 (by decide +kernel)

private theorem stage77056 : state 77056 = (19341,335364991612737875) :=
  advance (k:=256) stage76800 (by decide +kernel)

private theorem stage77312 : state 77312 = (19391,335328780955874333) :=
  advance (k:=256) stage77056 (by decide +kernel)

private theorem stage77568 : state 77568 = (19460,335278989622860736) :=
  advance (k:=256) stage77312 (by decide +kernel)

private theorem stage77824 : state 77824 = (19509,335243749597380627) :=
  advance (k:=256) stage77568 (by decide +kernel)

private theorem stage78080 : state 78080 = (19567,335202175673966833) :=
  advance (k:=256) stage77824 (by decide +kernel)

private theorem stage78336 : state 78336 = (19630,335157169584966157) :=
  advance (k:=256) stage78080 (by decide +kernel)

private theorem stage78592 : state 78592 = (19695,335110895536497669) :=
  advance (k:=256) stage78336 (by decide +kernel)

private theorem stage78848 : state 78848 = (19752,335070456593427212) :=
  advance (k:=256) stage78592 (by decide +kernel)

private theorem stage79104 : state 79104 = (19813,335027326274328414) :=
  advance (k:=256) stage78848 (by decide +kernel)

private theorem stage79360 : state 79360 = (19881,334979407082831305) :=
  advance (k:=256) stage79104 (by decide +kernel)

private theorem stage79616 : state 79616 = (19934,334942180734132587) :=
  advance (k:=256) stage79360 (by decide +kernel)

private theorem stage79872 : state 79872 = (19997,334898081804994056) :=
  advance (k:=256) stage79616 (by decide +kernel)

private theorem stage80128 : state 80128 = (20059,334854833524468901) :=
  advance (k:=256) stage79872 (by decide +kernel)

private theorem stage80384 : state 80384 = (20114,334816585279476836) :=
  advance (k:=256) stage80128 (by decide +kernel)

private theorem stage80640 : state 80640 = (20176,334773615217963569) :=
  advance (k:=256) stage80384 (by decide +kernel)

private theorem stage80896 : state 80896 = (20224,334740452043907676) :=
  advance (k:=256) stage80640 (by decide +kernel)

private theorem stage81152 : state 81152 = (20279,334702587526948049) :=
  advance (k:=256) stage80896 (by decide +kernel)

private theorem stage81408 : state 81408 = (20345,334657295498736627) :=
  advance (k:=256) stage81152 (by decide +kernel)

private theorem stage81664 : state 81664 = (20404,334616938490571795) :=
  advance (k:=256) stage81408 (by decide +kernel)

private theorem stage81920 : state 81920 = (20468,334573304374173322) :=
  advance (k:=256) stage81664 (by decide +kernel)

private theorem stage82176 : state 82176 = (20525,334534566277624371) :=
  advance (k:=256) stage81920 (by decide +kernel)

private theorem stage82432 : state 82432 = (20583,334495274372145817) :=
  advance (k:=256) stage82176 (by decide +kernel)

private theorem stage82688 : state 82688 = (20654,334447336147891140) :=
  advance (k:=256) stage82432 (by decide +kernel)

private theorem stage82944 : state 82944 = (20715,334406284495645551) :=
  advance (k:=256) stage82688 (by decide +kernel)

private theorem stage83200 : state 83200 = (20771,334368717072338070) :=
  advance (k:=256) stage82944 (by decide +kernel)

private theorem stage83456 : state 83456 = (20830,334329259633717839) :=
  advance (k:=256) stage83200 (by decide +kernel)

private theorem stage83712 : state 83712 = (20888,334290594703614121) :=
  advance (k:=256) stage83456 (by decide +kernel)

private theorem stage83968 : state 83968 = (20942,334254713815442921) :=
  advance (k:=256) stage83712 (by decide +kernel)

private theorem stage84224 : state 84224 = (21003,334214311284267165) :=
  advance (k:=256) stage83968 (by decide +kernel)

private theorem stage84480 : state 84480 = (21062,334175353585632835) :=
  advance (k:=256) stage84224 (by decide +kernel)

private theorem stage84736 : state 84736 = (21119,334137834994710103) :=
  advance (k:=256) stage84480 (by decide +kernel)

private theorem stage84992 : state 84992 = (21179,334098465124131878) :=
  advance (k:=256) stage84736 (by decide +kernel)

private theorem stage85248 : state 85248 = (21229,334065761201276851) :=
  advance (k:=256) stage84992 (by decide +kernel)

private theorem stage85504 : state 85504 = (21278,334033812025149578) :=
  advance (k:=256) stage85248 (by decide +kernel)

private theorem stage85760 : state 85760 = (21339,333994151073315393) :=
  advance (k:=256) stage85504 (by decide +kernel)

private theorem stage86016 : state 86016 = (21395,333957860230451220) :=
  advance (k:=256) stage85760 (by decide +kernel)

private theorem stage86272 : state 86272 = (21460,333915870297380163) :=
  advance (k:=256) stage86016 (by decide +kernel)

private theorem stage86528 : state 86528 = (21517,333879158649217032) :=
  advance (k:=256) stage86272 (by decide +kernel)

private theorem stage86784 : state 86784 = (21575,333841918766502480) :=
  advance (k:=256) stage86528 (by decide +kernel)

private theorem stage87040 : state 87040 = (21637,333802233715905223) :=
  advance (k:=256) stage86784 (by decide +kernel)

private theorem stage87296 : state 87296 = (21690,333768407534613265) :=
  advance (k:=256) stage87040 (by decide +kernel)

private theorem stage87552 : state 87552 = (21747,333732140457675377) :=
  advance (k:=256) stage87296 (by decide +kernel)

private theorem stage87808 : state 87808 = (21808,333693448183015673) :=
  advance (k:=256) stage87552 (by decide +kernel)

private theorem stage88064 : state 88064 = (21869,333654867261155724) :=
  advance (k:=256) stage87808 (by decide +kernel)

private theorem stage88320 : state 88320 = (21925,333619556817034981) :=
  advance (k:=256) stage88064 (by decide +kernel)

private theorem stage88576 : state 88576 = (21986,333581207588983006) :=
  advance (k:=256) stage88320 (by decide +kernel)

private theorem stage88832 : state 88832 = (22044,333544859008240268) :=
  advance (k:=256) stage88576 (by decide +kernel)

private theorem stage89088 : state 89088 = (22106,333506114971171313) :=
  advance (k:=256) stage88832 (by decide +kernel)

private theorem stage89344 : state 89344 = (22163,333470608554066184) :=
  advance (k:=256) stage89088 (by decide +kernel)

private theorem stage89600 : state 89600 = (22223,333433335721393383) :=
  advance (k:=256) stage89344 (by decide +kernel)

private theorem stage89856 : state 89856 = (22277,333399899197960108) :=
  advance (k:=256) stage89600 (by decide +kernel)

private theorem stage90112 : state 90112 = (22334,333364699984988033) :=
  advance (k:=256) stage89856 (by decide +kernel)

theorem certified_sharp_sieve : state 90343 = (22384,333333912672928850) :=
  advance (k:=231) stage90112 (by decide +kernel)

end SharpOddSieve

namespace CubeCounts
open OMA.S_oeis_a123365

/-- Odd solutions larger than one without a prime factor congruent to one modulo three
must have at least 22,385 distinct prime divisors. -/
theorem inert_odd_support_22385 {n : ℕ} (hn : 1<n) (odd : Odd n)
    (inert : ∀ p∈n.primeFactors, p%3=2) (hit : 3*cubes n=n+2) :
    22385 ≤ n.primeFactors.card :=
  SharpOddSieve.odd_support_from_state (by decide) SharpOddSieve.certified_sharp_sieve
    (by decide +kernel) hn odd inert hit

end CubeCounts

#print axioms SharpOddSieve.certified_sharp_sieve
#print axioms CubeCounts.inert_odd_support_22385
