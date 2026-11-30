import HubMassLower1052

/-! The tall primes with odd exponent have a bounded reciprocal sum.

Let `q` be a repeated odd prime with odd exponent `e`. Then `q + 1` divides `q ^ e + 1`.
Thus each odd prime factor of `q + 1` receives a supply from `q`, as it does from a simple
prime. The sieve for the simple primes applies to `q`. An induction on the dyadic blocks
bounds the reciprocal sum of these primes. The lower bound for the reciprocal sum of the
tall primes then holds for the tall primes with even exponent alone. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open FableSieveTail1052 (windowProduct)
open Erdos1052.PrimeSieve (upperConstant)

/-- The tall primes with odd exponent. -/
def tallOdd (n b : ℕ) : Finset ℕ := (tall n b).filter (fun q=>Odd (n.factorization q))

/-- The tall primes with even exponent. -/
def tallEven (n b : ℕ) : Finset ℕ := (tall n b).filter (fun q=>¬Odd (n.factorization q))

theorem tall_subset_repeats (n b : ℕ) : tall n b⊆repeats n := filter_subset _ _

theorem tallOdd_subset (n b : ℕ) : tallOdd n b⊆oddParts n := by
  intro q hq
  obtain ⟨ht,odd⟩ := mem_filter.mp hq
  obtain ⟨pm,q2,_⟩ := mem_repeats.mp (tall_subset_repeats n b ht)
  exact mem_filter.mpr ⟨pm,q2,odd⟩

theorem recip_le_two_mass (W : Finset ℕ) (pos : ∀q∈W,1≤q) :
    (∑q∈W,(q:ℝ)⁻¹)≤2*mass W := by
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro q hq
  have qp : (1:ℝ)≤q := by exact_mod_cast pos q hq
  rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
  linarith only [qp]

/-- The primes of odd exponent below one dyadic level, with one fixed sieve cutoff. -/
theorem lowOddMass {n y J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (W : Finset ℕ) (ws : W⊆oddParts n) (high : ∀p∈W,2*y^4≤p) (low : ∀p∈W,p.log2<J)
    (capped : ∀q∈primesThrough y ∅,n.factorization q≤1) :
    mass W ≤ (y:ℝ)⁻¹+upperConstant*densityTo y*(1+Real.log J) := by
  classical
  let Q := primesThrough y ∅
  let accepts (p : ℕ) := ∀q∈Q,¬q∣p+1
  let V := W.filter accepts
  let B := W.filter (fun p=>¬accepts p)
  have vw : V⊆W := filter_subset _ _
  have bw : B⊆W := filter_subset _ _
  have vcost := avoidedMass (J:=J) V ∅ (fun p hp=>(oddPart_prime (ws (vw hp))).1)
    (fun p hp=>high p (vw hp)) (fun p hp=>low p (vw hp)) (fun p hp=>(mem_filter.mp hp).2)
  have sift := siftOdd hn B Q (bw.trans ws) (fun q hq=>⟨(throughData hq).1,(throughData hq).2.1⟩)
  have empty : B.filter accepts=∅ := filter_false_of_mem (fun p hp=>(mem_filter.mp hp).2)
  change B.card≤(∑q∈Q,n.factorization q)+(B.filter accepts).card at sift
  rw [empty,card_empty,add_zero] at sift
  have few : (∑q∈Q,n.factorization q)≤y := by
    have sub : Q⊆Icc 1 y := fun q hq=>mem_Icc.mpr ⟨(throughData hq).1.one_le,(throughData hq).2.2⟩
    have cardle : Q.card≤y := by simpa using card_le_card sub
    have tot := sum_le_sum capped
    exact (by simpa using tot : _≤Q.card).trans cardle
  have nb : B.card≤y := sift.trans few
  have ypr : (0:ℝ)<y := by exact_mod_cast yp
  have each : ∀p∈B,((p:ℝ)+1)⁻¹≤((y:ℝ)*(y:ℝ))⁻¹ := by
    intro p hp
    have lo := high p (bw hp)
    have sq : y^2≤y^4 := Nat.pow_le_pow_right yp (by decide)
    rw [pow_two] at sq
    have nat : y*y≤p+1 := by omega
    apply inv_anti₀ (by positivity)
    exact_mod_cast nat
  have bsum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at bsum
  have bcost : mass B≤(y:ℝ)⁻¹ := by
    have step : (B.card:ℝ)*((y:ℝ)*(y:ℝ))⁻¹≤(y:ℝ)*((y:ℝ)*(y:ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nb) (by positivity)
    have value : (y:ℝ)*((y:ℝ)*(y:ℝ))⁻¹=(y:ℝ)⁻¹ := by field_simp
    unfold mass
    linarith only [bsum,step,value]
  have split : mass V+mass B=mass W := sum_filter_add_sum_filter_not W _ _
  linarith only [split,vcost,bcost]

/-- **The tall primes with odd exponent.** Their reciprocal sum is at most 1, if the least
repeated prime is large in terms of the reciprocal sum `E` of the tall primes with even
exponent. The two hypotheses on `Jc` make this precise. -/
theorem oddTallBounded {n y Jc : ℕ} (b : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (far : ∀r∈repeats n,2*y^4<r) {E : ℝ} (even : (∑q∈tallEven n b,(q:ℝ)⁻¹)≤E)
    (big : 18≤Jc) (deep : 4*(b+2)≤Jc)
    (lowSmall : (y:ℝ)⁻¹+upperConstant*densityTo y*(1+Real.log Jc)≤1/4)
    (highSmall : (8*((b:ℝ)+2)*upperConstant*Real.exp (2+(E+1))/Real.log 2+1)*(Jc:ℝ)⁻¹≤1/4) :
    (∑q∈tallOdd n b,(q:ℝ)⁻¹)≤1 := by
  classical
  have capped : ∀q∈primesThrough y ∅,n.factorization q≤1 :=
    cutoffCapacity (y:=y) (n:=n) ∅ (by
      intro q hq le
      have h := far q hq
      have yp4 : y≤y^4 := Nat.le_self_pow (by decide) _
      exfalso
      omega)
  have key : ∀N : ℕ,(∑q∈(tallOdd n b).filter (fun q : ℕ=>q.log2<N),(q:ℝ)⁻¹)≤1 := by
    intro N
    induction N with
    | zero =>
      have empty : (tallOdd n b).filter (fun q : ℕ=>q.log2<0)=∅ :=
        filter_false_of_mem (fun q _=>Nat.not_lt_zero _)
      rw [empty,sum_empty]
      norm_num
    | succ N ih =>
      let W := (tallOdd n b).filter (fun q : ℕ=>q.log2<N+1)
      have wt : W⊆tallOdd n b := filter_subset _ _
      have ws : W⊆oddParts n := wt.trans (tallOdd_subset n b)
      let Wl := W.filter (fun q : ℕ=>q.log2<Jc)
      let Wh := W.filter (fun q : ℕ=>¬q.log2<Jc)
      have lw : Wl⊆W := filter_subset _ _
      have hw : Wh⊆W := filter_subset _ _
      have rep (q : ℕ) (hq : q∈W) : q∈repeats n :=
        tall_subset_repeats n b (mem_filter.mp (wt hq)).1
      have lowPart := lowOddMass (J:=Jc) hn yp Wl (lw.trans ws)
        (fun p hp=>(far p (rep p (lw hp))).le) (fun p hp=>(mem_filter.mp hp).2) capped
      have highPart := highMassLocal (J:=Jc) (H:=E+1) b hn Wh (hw.trans ws) big deep
        (fun p hp=>Nat.le_of_not_gt (mem_filter.mp hp).2) (by
          intro p hp
          let j := p.log2
          have jN : j<N+1 := (mem_filter.mp (hw hp)).2
          have jJ : Jc≤j := Nat.le_of_not_gt (mem_filter.mp hp).2
          let S := (tall n b).filter (fun q=>q≤blockCutoff b j)
          have parts : (∑q∈S.filter (fun q=>Odd (n.factorization q)),(q:ℝ)⁻¹)
              +(∑q∈S.filter (fun q=>¬Odd (n.factorization q)),(q:ℝ)⁻¹)=∑q∈S,(q:ℝ)⁻¹ :=
            sum_filter_add_sum_filter_not S _ _
          have evenSub : S.filter (fun q=>¬Odd (n.factorization q))⊆tallEven n b := by
            intro q hq
            obtain ⟨hs,ne⟩ := mem_filter.mp hq
            exact mem_filter.mpr ⟨(mem_filter.mp hs).1,ne⟩
          have oddSub : S.filter (fun q=>Odd (n.factorization q))
              ⊆(tallOdd n b).filter (fun q : ℕ=>q.log2<N) := by
            intro q hq
            obtain ⟨hs,odd⟩ := mem_filter.mp hq
            obtain ⟨ht,le⟩ := mem_filter.mp hs
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨ht,odd⟩,?_⟩
            have qpos : q≠0 :=
              (Nat.prime_of_mem_primeFactors (mem_repeats.mp (tall_subset_repeats n b ht)).1).ne_zero
            let k := j/(4*(b+2))
            have kj : k<j := by
              have small : k≤j/8 := Nat.div_le_div_left (by omega) (by decide)
              omega
            have below : q<2^(k+1) := lt_of_le_of_lt le (Nat.pow_lt_pow_right (by decide) (by omega))
            have lg : q.log2<k+1 := (Nat.log2_lt qpos).mpr below
            omega
          have evenLe := (sum_le_sum_of_subset_of_nonneg evenSub (f:=fun q : ℕ=>(q:ℝ)⁻¹)
            (fun _ _ _=>by positivity)).trans even
          have oddLe := (sum_le_sum_of_subset_of_nonneg oddSub (f:=fun q : ℕ=>(q:ℝ)⁻¹)
            (fun _ _ _=>by positivity)).trans ih
          change (∑q∈S,(q:ℝ)⁻¹)≤E+1
          linarith only [parts,evenLe,oddLe])
      have split : mass Wl+mass Wh=mass W := sum_filter_add_sum_filter_not W _ _
      have double := recip_le_two_mass W (fun q hq=>(oddPart_prime (ws hq)).1.one_le)
      change (∑q∈W,(q:ℝ)⁻¹)≤1
      linarith only [double,split,lowPart,highPart,lowSmall,highSmall]
  let N := (tallOdd n b).sup Nat.log2+1
  have all : (tallOdd n b).filter (fun q : ℕ=>q.log2<N)=tallOdd n b := by
    apply filter_true_of_mem
    intro q hq
    have top : q.log2≤(tallOdd n b).sup Nat.log2 := le_sup (f:=Nat.log2) hq
    exact Nat.lt_succ_of_le top
  have final := key N
  rw [all] at final
  exact final

/-- **A lower bound for the reciprocal sum of the tall primes with even exponent.** There is
an absolute constant `A`. Let `b` be a level. Each unitary perfect number with binary
exponent at least 10 has a repeated odd prime `r` with
`log r ≤ A * (1 + log (b + 2)) * (1 + ∑ 1 / q)`. The sum is over the repeated odd primes
`q` with an even exponent that is more than `q ^ b`. -/
theorem evenTallMass : ∃A : ℕ,∀b n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 →
    ∃r∈repeats n,Real.log r≤A*(1+Real.log ((b:ℝ)+2))*(1+∑q∈tallEven n b,(q:ℝ)⁻¹) := by
  classical
  obtain ⟨A₀,uniform⟩ := tallMassUniform
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have e2 := Real.exp_pos 2
  have e3 := Real.exp_pos 3
  let k₁ : ℝ := 8*upperConstant*Real.exp 3/Real.log 2+1
  have k₁p : 1≤k₁ := by
    have : 0≤8*upperConstant*Real.exp 3/Real.log 2 := by positivity
    dsimp only [k₁]
    linarith only [this]
  let κ : ℝ := 4*k₁+14
  have κp : 18≤κ := by dsimp only [κ]; linarith only [k₁p]
  have lκ : 0≤Real.log κ := Real.log_nonneg (by linarith only [κp])
  let a₁ : ℝ := 40*upperConstant*Real.exp 2*(1+Real.log κ)
  have a₁p : 0≤a₁ := by dsimp only [a₁]; positivity
  obtain ⟨A,large⟩ := exists_nat_gt (a₁+2*A₀+40)
  have a0p : (0:ℝ)≤(A₀:ℝ) := by positivity
  refine ⟨A,?_⟩
  intro b n hn ten
  by_contra! far
  have bpos : (0:ℝ)<(b:ℝ)+2 := by positivity
  have b2 : (2:ℝ)≤(b:ℝ)+2 := by
    have : (0:ℝ)≤(b:ℝ) := by positivity
    linarith only [this]
  let lam : ℝ := 1+Real.log ((b:ℝ)+2)
  have lb : 0≤Real.log ((b:ℝ)+2) := Real.log_nonneg (by linarith only [b2])
  have lam1 : 1≤lam := by dsimp only [lam]; linarith only [lb]
  let E : ℝ := ∑q∈tallEven n b,(q:ℝ)⁻¹
  have en : 0≤E := sum_nonneg (fun q _=>by positivity)
  let t : ℝ := A*lam*(1+E)
  have ap : (40:ℝ)<A := by linarith only [large,a₁p,a0p]
  have tA : (A:ℝ)≤t := by
    have one : (A:ℝ)≤A*lam := by nlinarith only [lam1,ap]
    have two : (A:ℝ)*lam≤A*lam*(1+E) := by
      have pos : (0:ℝ)≤A*lam := by nlinarith only [lam1,ap]
      nlinarith only [pos,en]
    dsimp only [t]
    linarith only [one,two]
  have t5 : 8<t/5 := by linarith only [tA,ap]
  have e5 : 9<Real.exp (t/5) := by
    have := Real.add_one_le_exp (t/5)
    linarith only [this,t5]
  let y := ⌊Real.exp (t/5)⌋₊
  have yle : (y:ℝ)≤Real.exp (t/5) := Nat.floor_le (Real.exp_pos _).le
  have ylt : Real.exp (t/5)<(y:ℝ)+1 := Nat.lt_floor_add_one _
  have y8 : (8:ℝ)<y := by linarith only [e5,ylt]
  have yp : 0<y := by
    have : (0:ℝ)<y := by linarith only [y8]
    exact_mod_cast this
  have ypr : (0:ℝ)<y := by exact_mod_cast yp
  have rfar : ∀r∈repeats n,2*y^4<r := by
    intro r hr
    have lr := far r hr
    change t<Real.log r at lr
    have rp : (0:ℝ)<r := by
      have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
      exact_mod_cast this
    have bigr : Real.exp t<r := (Real.lt_log_iff_exp_lt rp).mp lr
    have pw : (y:ℝ)^4≤Real.exp (t/5)^4 := pow_le_pow_left₀ ypr.le yle 4
    have prod : Real.exp (t/5)*Real.exp (t/5)^4=Real.exp t := by
      rw [←Real.exp_nat_mul,←Real.exp_add]
      congr 1
      push_cast
      ring
    have e4 : 0<Real.exp (t/5)^4 := by positivity
    have small : (2:ℝ)*(y:ℝ)^4<r := by nlinarith only [pw,prod,e5,e4,bigr]
    exact_mod_cast small
  let c : ℝ := 8*((b:ℝ)+2)*upperConstant*Real.exp (2+(E+1))/Real.log 2+1
  have cp : 1≤c := by
    have : 0≤8*((b:ℝ)+2)*upperConstant*Real.exp (2+(E+1))/Real.log 2 := by positivity
    dsimp only [c]
    linarith only [this]
  let Jc := ⌈4*c⌉₊+18+4*(b+2)
  have j18 : 18≤Jc := by dsimp only [Jc]; omega
  have jdeep : 4*(b+2)≤Jc := by dsimp only [Jc]; omega
  have jr : (4*c:ℝ)≤(Jc:ℝ) := by
    have := Nat.le_ceil (4*c)
    dsimp only [Jc]
    push_cast
    linarith only [this,bpos]
  have jpos : (0:ℝ)<Jc := by linarith only [cp,jr]
  have jupper : (Jc:ℝ)≤4*c+19+4*((b:ℝ)+2) := by
    have := Nat.ceil_lt_add_one (show (0:ℝ)≤4*c by linarith only [cp])
    dsimp only [Jc]
    push_cast
    linarith only [this]
  have highSmall : c*(Jc:ℝ)⁻¹≤1/4 := by
    rw [←div_eq_mul_inv,div_le_iff₀ jpos]
    linarith only [jr]
  have eE : 1≤Real.exp E := Real.one_le_exp en
  have cle : c≤((b:ℝ)+2)*k₁*Real.exp E := by
    have eq : Real.exp (2+(E+1))=Real.exp 3*Real.exp E := by
      rw [←Real.exp_add]
      congr 1
      ring
    have base : 0≤8*upperConstant*Real.exp 3/Real.log 2 := by positivity
    have expand : ((b:ℝ)+2)*k₁*Real.exp E
        =8*((b:ℝ)+2)*upperConstant*(Real.exp 3*Real.exp E)/Real.log 2+((b:ℝ)+2)*Real.exp E := by
      dsimp only [k₁]
      ring
    dsimp only [c]
    rw [eq,expand]
    nlinarith only [eE,b2]
  have jle : (Jc:ℝ)≤((b:ℝ)+2)*κ*Real.exp E := by
    have expand : ((b:ℝ)+2)*κ*Real.exp E=4*(((b:ℝ)+2)*k₁*Real.exp E)+14*(((b:ℝ)+2)*Real.exp E) := by
      dsimp only [κ]
      ring
    have room : 19+4*((b:ℝ)+2)≤14*(((b:ℝ)+2)*Real.exp E) := by nlinarith only [eE,b2]
    rw [expand]
    linarith only [jupper,cle,room]
  have logJ : Real.log Jc≤Real.log ((b:ℝ)+2)+Real.log κ+E := by
    have κpos : (0:ℝ)<κ := by linarith only [κp]
    have mono := Real.log_le_log jpos jle
    rw [Real.log_mul (by positivity) (Real.exp_pos E).ne',Real.log_mul bpos.ne' κpos.ne',
      Real.log_exp] at mono
    exact mono
  have rho := windowProduct y ∅ (H:=0) (by simp)
  change densityTo y*Real.log ((y:ℝ)+1)≤Real.exp (2+0) at rho
  rw [add_zero] at rho
  have dn := densityTo_nonneg y ∅
  have ylog : t/5<Real.log ((y:ℝ)+1) := (Real.lt_log_iff_exp_lt (by positivity)).mpr ylt
  have tpos : 0<t := by linarith only [tA,ap]
  have dens : densityTo y≤5*Real.exp 2/t := by
    rw [le_div_iff₀ tpos]
    have cross := mul_le_mul_of_nonneg_left ylog.le dn
    linarith only [cross,rho]
  have term1 : (y:ℝ)⁻¹≤1/8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) y8.le
  have term2 : upperConstant*densityTo y*(1+Real.log Jc)≤1/8 := by
    have factor : 1+Real.log Jc≤(1+Real.log κ)*lam*(1+E) := by
      have first : 1+Real.log Jc≤1+Real.log κ+Real.log ((b:ℝ)+2)+E := by linarith only [logJ]
      have prod : 1+Real.log κ+Real.log ((b:ℝ)+2)≤(1+Real.log κ)*lam := by
        dsimp only [lam]
        nlinarith only [lκ,lb]
      have one : 1≤(1+Real.log κ)*lam := by nlinarith only [lκ,lam1]
      have extra := mul_nonneg (sub_nonneg.mpr one) en
      linarith only [first,prod,extra]
    have fpos : 0≤1+Real.log Jc := by
      have one : (1:ℝ)≤(Jc:ℝ) := by
        have : 1≤Jc := by omega
        exact_mod_cast this
      have := Real.log_nonneg one
      linarith only [this]
    have ud : upperConstant*densityTo y≤upperConstant*(5*Real.exp 2/t) :=
      mul_le_mul_of_nonneg_left dens up
    have udn : 0≤upperConstant*(5*Real.exp 2/t) := by positivity
    have chain := mul_le_mul ud factor fpos udn
    have value : upperConstant*(5*Real.exp 2/t)*((1+Real.log κ)*lam*(1+E))
        =5*upperConstant*Real.exp 2*(1+Real.log κ)/A := by
      have an : (A:ℝ)≠0 := by linarith only [ap]
      have gp : (1+E)≠0 := by linarith only [en]
      have ln : lam≠0 := by linarith only [lam1]
      dsimp only [t]
      field_simp
    have alarge : a₁<A := by linarith only [large,a0p]
    have final : 5*upperConstant*Real.exp 2*(1+Real.log κ)/A≤1/8 := by
      have apos : (0:ℝ)<A := by linarith only [ap]
      rw [div_le_iff₀ apos]
      dsimp only [a₁] at alarge
      linarith only [alarge]
    linarith only [chain,value,final]
  have lowSmall : (y:ℝ)⁻¹+upperConstant*densityTo y*(1+Real.log Jc)≤1/4 := by
    linarith only [term1,term2]
  have oddBound := oddTallBounded (y:=y) (Jc:=Jc) b hn yp rfar (le_refl E) j18 jdeep lowSmall
    highSmall
  have parts : (∑q∈tallOdd n b,(q:ℝ)⁻¹)+(∑q∈tallEven n b,(q:ℝ)⁻¹)=∑q∈tall n b,(q:ℝ)⁻¹ :=
    sum_filter_add_sum_filter_not (tall n b) _ _
  obtain ⟨r,hr,le⟩ := uniform b n hn ten
  have lr := far r hr
  change t<Real.log r at lr
  have total : 1+(∑q∈tall n b,(q:ℝ)⁻¹)≤2*(1+E) := by
    change (∑q∈tallOdd n b,(q:ℝ)⁻¹)+E=_ at parts
    linarith only [parts,oddBound,en]
  have lampos : (0:ℝ)≤(A₀:ℝ)*lam := by nlinarith only [a0p,lam1]
  have chain : Real.log r≤(A₀:ℝ)*lam*(2*(1+E)) := le.trans (mul_le_mul_of_nonneg_left total lampos)
  have compare : (A₀:ℝ)*lam*(2*(1+E))≤t := by
    have pos : 0≤lam*(1+E) := by nlinarith only [lam1,en]
    have two : 2*(A₀:ℝ)≤A := by linarith only [large,a₁p]
    have scaled := mul_le_mul_of_nonneg_right two pos
    dsimp only [t]
    nlinarith only [scaled]
  linarith only [lr,chain,compare]

/-- **Odd tall exponents.** There is an absolute constant `A`. Let `n` be a unitary perfect
number with binary exponent at least 10. Assume that each repeated odd prime `q` with
exponent more than `q ^ b` has odd exponent. Then some repeated odd prime is at most
`(3 * (b + 2)) ^ A`. -/
theorem oddTallRatio : ∃A : ℕ,∀b n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∀q∈repeats n,q^b<n.factorization q → Odd (n.factorization q)) →
    ∃r∈repeats n,r≤(3*(b+2))^A := by
  obtain ⟨A,bound⟩ := evenTallMass
  refine ⟨A,fun b n hn ten parity=>?_⟩
  obtain ⟨r,hr,le⟩ := bound b n hn ten
  have none : tallEven n b=∅ := by
    apply filter_false_of_mem
    intro q hq
    obtain ⟨rq,tallq⟩ := mem_filter.mp hq
    exact not_not.mpr (parity q rq tallq)
  rw [none,sum_empty,add_zero,mul_one] at le
  refine ⟨r,hr,?_⟩
  have rp : (0:ℝ)<r := by
    have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
    exact_mod_cast this
  have bpos : (0:ℝ)<(b:ℝ)+2 := by positivity
  have e3 : Real.exp 1≤3 := by
    have := Real.exp_one_lt_d9
    linarith only [this]
  have size : (r:ℝ)≤(3*((b:ℝ)+2))^A := by
    calc (r:ℝ) = Real.exp (Real.log r) := (Real.exp_log rp).symm
      _ ≤ Real.exp (A*(1+Real.log ((b:ℝ)+2))) := Real.exp_le_exp.mpr le
      _ = Real.exp (1+Real.log ((b:ℝ)+2))^A := by rw [←Real.exp_nat_mul]
      _ = (Real.exp 1*((b:ℝ)+2))^A := by rw [Real.exp_add,Real.exp_log bpos]
      _ ≤ (3*((b:ℝ)+2))^A := by
        apply pow_le_pow_left₀ (by positivity)
        exact mul_le_mul_of_nonneg_right e3 bpos.le
  exact_mod_cast size

/-- **A large even exponent.** There is an absolute constant `A`. Let `n` be a unitary perfect
number with binary exponent at least 10. If each even exponent of a repeated odd prime is at
most `M`, then some repeated odd prime is at most `(3 * (⌊log₂ M⌋ + 3)) ^ A`. -/
theorem evenExponentLarge : ∃A : ℕ,∀n M : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 →
    (∀q∈repeats n,¬Odd (n.factorization q) → n.factorization q≤M) →
    ∃r∈repeats n,r≤(3*(M.log2+3))^A := by
  obtain ⟨A,bound⟩ := oddTallRatio
  refine ⟨A,fun n M hn ten cap=>?_⟩
  have h := bound (M.log2+1) n hn ten (by
    intro q hq tallq
    by_contra even
    have le := cap q hq even
    have q2 : 2≤q := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hq).1).two_le
    have big : M<2^(M.log2+1) := Nat.lt_log2_self
    have pw : 2^(M.log2+1)≤q^(M.log2+1) := Nat.pow_le_pow_left q2 _
    omega)
  exact h

#print axioms oddTallBounded
#print axioms evenTallMass
#print axioms oddTallRatio
#print axioms evenExponentLarge
end Erdos1052.RepeatedMassSieve.HubGap
