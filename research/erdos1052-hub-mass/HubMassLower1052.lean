import DenseExceptionalReduction1052

/-! The reciprocal sum of the repeated odd primes of a unitary perfect number is at
least a fixed multiple of the logarithm of the least repeated odd prime.

The sieve cutoff of a dyadic block grows with the block. The tall primes are not in the
sieve. A repeated prime `q` is tall at level `b` if its exponent is more than `q ^ b`.
The cost of this exclusion is the exponential of their reciprocal sum. The sum over all
blocks converges. The proof does not use the binary exponent. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open FableSieveTail1052 (multiplicityExceptions dyadicSum windowProduct)
open Erdos1052.PrimeSieve (upperConstant sieveUpper)

theorem throughData {y q : ℕ} {E : Finset ℕ} (mem : q∈primesThrough y E) : q.Prime ∧ q≠2 ∧ q≤y := by
  obtain ⟨lo,exc⟩ := mem_sdiff.mp mem
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp lo
  exact ⟨pr,fun eq=>exc (mem_insert.mpr (Or.inl eq)),le⟩

theorem densityTo_nonneg (y : ℕ) (E : Finset ℕ) : 0≤densityTo y E := by
  apply prod_nonneg
  intro q hq
  have lo : (1:ℝ)≤q := by exact_mod_cast (throughData hq).1.one_le
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ lo)

theorem tailSquares {J : ℕ} (jp : 0<J) (S : Finset ℕ) (lo : ∀j∈S,J≤j) :
    (∑j∈S,(((j:ℝ)+1)^2)⁻¹) ≤ (J:ℝ)⁻¹ := by
  have key : ∀N : ℕ,J≤N → (∑j∈Ico J N,(((j:ℝ)+1)^2)⁻¹) ≤ (J:ℝ)⁻¹-(N:ℝ)⁻¹ := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => simp
    | succ N hN ih =>
      rw [sum_Ico_succ_top hN]
      have np : (0:ℝ)<N := by exact_mod_cast (jp.trans_le hN)
      have eq : (N:ℝ)⁻¹-((N:ℝ)+1)⁻¹ = ((N:ℝ)*((N:ℝ)+1))⁻¹ := by
        field_simp
        ring
      have step : (((N:ℝ)+1)^2)⁻¹ ≤ ((N:ℝ)*((N:ℝ)+1))⁻¹ := by
        apply inv_anti₀ (by positivity)
        nlinarith only [np]
      push_cast
      linarith only [ih,step,eq]
  let N := max J (S.sup id+1)
  have sub : S⊆Ico J N := by
    intro j hj
    have top : j≤S.sup id := le_sup (f:=id) hj
    exact mem_Ico.mpr ⟨lo j hj,lt_of_lt_of_le (Nat.lt_succ_of_le top) (le_max_right ..)⟩
  have mono := sum_le_sum_of_subset_of_nonneg sub (f:=fun j : ℕ=>(((j:ℝ)+1)^2)⁻¹)
    (fun j _ _=>by positivity)
  have bound := key N (le_max_left ..)
  have np : (0:ℝ)≤(N:ℝ)⁻¹ := by positivity
  linarith only [mono,bound,np]

theorem squareSmall : ∀k : ℕ,9≤k → 4*(k+1)^2≤2^k := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
    rw [pow_succ]
    have grow : (k+1+1)^2≤2*(k+1)^2 := by nlinarith only [hk]
    calc 4*(k+1+1)^2 ≤ 4*(2*(k+1)^2) := Nat.mul_le_mul_left 4 grow
      _ = (4*(k+1)^2)*2 := by ring
      _ ≤ 2^k*2 := Nat.mul_le_mul_right 2 ih

/-- The odd primes of `n` with odd exponent. A simple prime is one of them. -/
def oddParts (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p=>p≠2 ∧ Odd (n.factorization p))

theorem simples_subset_oddParts (n : ℕ) : simples n⊆oddParts n := by
  intro p hp
  obtain ⟨pm,p2,one⟩ := mem_simples.mp hp
  exact mem_filter.mpr ⟨pm,p2,by rw [one]; exact odd_one⟩

theorem oddPart_prime {n p : ℕ} (hp : p∈oddParts n) : p.Prime ∧ p≠2 :=
  ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1,(mem_filter.mp hp).2.1⟩

/-- Sift a set of primes of odd exponent by any set of odd primes. The cost is the total
valuation. For an odd exponent `e`, the number `p + 1` divides `p ^ e + 1`. -/
theorem siftOdd {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (W Q : Finset ℕ)
    (ws : W⊆oddParts n) (qs : ∀q∈Q,q.Prime ∧ q≠2) :
    W.card ≤ (∑q∈Q,n.factorization q) + (W.filter (fun p=>∀q∈Q,¬q∣p+1)).card := by
  classical
  let R := W.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1)
  have bound := multiplicityExceptions hn W Q (ws.trans (filter_subset _ _)) qs
  let V := W.filter (fun p=>∀q∈Q,¬q∣p+1)
  have inc : W\R⊆V := by
    intro p hp
    obtain ⟨pp,nr⟩ := mem_sdiff.mp hp
    have odd := (mem_filter.mp (ws pp)).2.2
    refine mem_filter.mpr ⟨pp,?_⟩
    intro q hq dv
    have lift : p+1∣p^n.factorization p+1 := by
      have h := odd.nat_add_dvd_pow_add_pow (x:=p) (y:=1)
      simpa only [one_pow] using h
    exact nr (mem_filter.mpr ⟨pp,q,hq,dv.trans lift⟩)
  have c := card_sdiff_add_card_eq_card (show R⊆W from filter_subset _ _)
  have cc := card_le_card inc
  change R.card≤_ at bound
  change W.card≤_+V.card
  omega

/-- The sieve product uses only the excluded primes up to the cutoff. -/
theorem densityTo_local (y : ℕ) (E : Finset ℕ) :
    densityTo y E=densityTo y (E.filter (fun q=>q≤y)) := by
  unfold densityTo
  congr 1
  ext q
  unfold primesThrough
  simp only [mem_sdiff,mem_insert,mem_filter,Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨le,pr⟩,out⟩
    exact ⟨⟨le,pr⟩,fun h=>out (h.imp id (fun h=>h.1))⟩
  · rintro ⟨⟨le,pr⟩,out⟩
    exact ⟨⟨le,pr⟩,fun h=>out (h.imp id (fun h=>⟨h,le⟩))⟩

/-- The repeated odd primes `q` of `n` with exponent more than `q ^ b`. -/
def tall (n b : ℕ) : Finset ℕ := (repeats n).filter (fun q=>q^b<n.factorization q)

theorem tall_zero (n : ℕ) : tall n 0=repeats n := by
  apply filter_true_of_mem
  intro q hq
  obtain ⟨pm,_,ne⟩ := mem_repeats.mp hq
  have pos : n.factorization q≠0 := by
    rw [←Finsupp.mem_support_iff,Nat.support_factorization]
    exact pm
  rw [pow_zero]
  omega

/-- The sieve cutoff of the dyadic block `j` at level `b`. -/
def blockCutoff (b j : ℕ) : ℕ := 2^(j/(4*(b+2)))

/-- The simple primes of one dyadic block, with the tall primes out of the sieve. -/
theorem rawBlock {n j : ℕ} (b : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (W : Finset ℕ)
    (ws : W⊆oddParts n) (big : 18≤j) :
    ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ) ≤
      (2:ℝ)^j*(upperConstant*densityTo (blockCutoff b j) (tall n b)*((j:ℝ)+1)⁻¹+(((j:ℝ)+1)^2)⁻¹) := by
  classical
  let D := 4*(b+2)
  let k := j/D
  let y := blockCutoff b j
  have yk : y=2^k := rfl
  let E := tall n b
  let Q := primesThrough y E
  let accepts (p : ℕ) := ∀q∈Q,¬q∣p+1
  let V := W.filter (fun p : ℕ=>p.log2=j)
  let G := V.filter accepts
  let B := V.filter (fun p=>¬accepts p)
  have vw : V⊆W := filter_subset _ _
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have kD : k*D≤j := Nat.div_mul_le_self j D
  have k4 : 4*k≤j := by
    have : 4*k≤k*D := by
      rw [Nat.mul_comm k D]
      exact Nat.mul_le_mul_right k (by omega)
    omega
  have kb : k*(b+1)≤j/4 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have : k*(b+1)*4≤k*D := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left k (by omega)
    omega
  have y4 : y^4≤2^j := by
    rw [yk,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ypos : 0<y := by rw [yk]; positivity
  have sift := siftOdd hn B Q ((filter_subset _ _).trans (vw.trans ws))
    (fun q hq=>⟨(throughData hq).1,(throughData hq).2.1⟩)
  have empty : B.filter accepts=∅ := filter_false_of_mem (fun p hp=>(mem_filter.mp hp).2)
  change B.card≤(∑q∈Q,n.factorization q)+(B.filter accepts).card at sift
  rw [empty,card_empty,add_zero] at sift
  have cap : ∀q∈Q,n.factorization q≤y^b := by
    intro q hq
    obtain ⟨pr,odd,le⟩ := throughData hq
    by_cases rep : q∈repeats n
    · have out : q∉E := fun h=>(mem_sdiff.mp hq).2 (mem_insert_of_mem h)
      have low : ¬q^b<n.factorization q := fun h=>out (mem_filter.mpr ⟨rep,h⟩)
      exact (Nat.le_of_not_gt low).trans (Nat.pow_le_pow_left le b)
    · have one : n.factorization q≤1 := by
        by_contra! large
        exact rep (mem_repeats.mpr ⟨by
          rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega,odd,by omega⟩)
      exact one.trans (Nat.one_le_pow _ _ ypos)
  have few : (∑q∈Q,n.factorization q)≤y^(b+1) := by
    have sub : Q⊆Icc 1 y := fun q hq=>mem_Icc.mpr ⟨(throughData hq).1.one_le,(throughData hq).2.2⟩
    have cardle : Q.card≤y := by simpa using card_le_card sub
    have tot := sum_le_sum cap
    rw [sum_const,smul_eq_mul] at tot
    calc (∑q∈Q,n.factorization q) ≤ Q.card*y^b := tot
      _ ≤ y*y^b := Nat.mul_le_mul_right _ cardle
      _ = y^(b+1) := by rw [pow_succ,Nat.mul_comm]
  have nb : B.card≤y^(b+1) := sift.trans few
  have badNat : y^(b+1)*(j+1)^2≤2^j := by
    have half := squareSmall (j/2) (by omega)
    have lin : j+1≤2*(j/2+1) := by omega
    have sq : (j+1)^2≤2^(j/2) := by
      calc (j+1)^2 ≤ (2*(j/2+1))^2 := Nat.pow_le_pow_left lin 2
        _ = 4*(j/2+1)^2 := by ring
        _ ≤ 2^(j/2) := half
    have yb : y^(b+1)≤2^(j/4) := by
      rw [yk,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) kb
    calc y^(b+1)*(j+1)^2 ≤ 2^(j/4)*2^(j/2) := Nat.mul_le_mul yb sq
      _ = 2^(j/4+j/2) := by rw [pow_add]
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have bad : (B.card:ℝ)≤(2:ℝ)^j*(((j:ℝ)+1)^2)⁻¹ := by
    have c1 : (B.card:ℝ)≤((y^(b+1):ℕ):ℝ) := by exact_mod_cast nb
    have c2 : ((y^(b+1):ℕ):ℝ)*((j:ℝ)+1)^2≤(2:ℝ)^j := by exact_mod_cast badNat
    have c3 : ((y^(b+1):ℕ):ℝ)≤(2:ℝ)^j*(((j:ℝ)+1)^2)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact c2
    exact c1.trans c3
  have sv := sieveUpper j Q G
    (fun q hq=>⟨(throughData hq).1,(throughData hq).2.1,
      (Nat.pow_le_pow_left (throughData hq).2.2 4).trans y4⟩)
    (fun p hp=>⟨(oddPart_prime (ws (vw (mem_filter.mp hp).1))).1,
      (mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  change (G.card:ℝ)≤upperConstant*2^j/((j:ℝ)+1)*densityTo y E at sv
  have good : (G.card:ℝ)≤(2:ℝ)^j*(upperConstant*densityTo y E*((j:ℝ)+1)⁻¹) := by
    apply sv.trans_eq
    rw [div_eq_mul_inv]
    ring
  have split : G.card+B.card=V.card := card_filter_add_card_filter_not accepts
  have splitR : (V.card:ℝ)=(G.card:ℝ)+(B.card:ℝ) := by exact_mod_cast split.symm
  change (V.card:ℝ)≤(2:ℝ)^j*(upperConstant*densityTo y E*((j:ℝ)+1)⁻¹+(((j:ℝ)+1)^2)⁻¹)
  rw [splitR,mul_add]
  linarith only [good,bad]

/-- The block estimate with the product over the sieve primes replaced by the Mertens bound. -/
theorem highBlock {n j : ℕ} (b : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (W : Finset ℕ)
    (ws : W⊆oddParts n) {H : ℝ}
    (eh : (∑q∈(tall n b).filter (fun q=>q≤blockCutoff b j),(q:ℝ)⁻¹)≤H)
    (big : 18≤j) (deep : 4*(b+2)≤j) :
    ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ) ≤
      (2:ℝ)^j*((8*((b:ℝ)+2)*upperConstant*Real.exp (2+H)/Real.log 2+1)*(((j:ℝ)+1)^2)⁻¹) := by
  have raw := rawBlock b hn W ws big
  let D := 4*(b+2)
  let k := j/D
  let y := blockCutoff b j
  have yk : y=2^k := rfl
  let E := tall n b
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have jr : (0:ℝ)<(j:ℝ)+1 := by positivity
  have rho := windowProduct y (E.filter (fun q=>q≤y)) eh
  change densityTo y (E.filter (fun q=>q≤y))*Real.log ((y:ℝ)+1)≤Real.exp (2+H) at rho
  rw [←densityTo_local] at rho
  have dn := densityTo_nonneg y E
  have kpos : 1≤k := (Nat.one_le_div_iff (by omega)).mpr deep
  have modlt : j%D<D := Nat.mod_lt j (by omega)
  have decomp : D*k+j%D=j := Nat.div_add_mod j D
  have quarter : j+1≤2*(D*k) := by
    have : D≤D*k := Nat.le_mul_of_pos_right D kpos
    omega
  have qr : (j:ℝ)+1≤8*((b:ℝ)+2)*(k:ℝ) := by
    have cast : ((j+1:ℕ):ℝ)≤((2*(D*k):ℕ):ℝ) := by exact_mod_cast quarter
    have val : ((2*(D*k):ℕ):ℝ)=8*((b:ℝ)+2)*(k:ℝ) := by
      simp only [D]
      push_cast
      ring
    rw [val] at cast
    push_cast at cast
    exact cast
  have ycast : (y:ℝ)=(2:ℝ)^k := by rw [yk]; push_cast; rfl
  have bpos : (0:ℝ)<(b:ℝ)+2 := by positivity
  have ylog : ((j:ℝ)+1)*Real.log 2/(8*((b:ℝ)+2))≤Real.log ((y:ℝ)+1) := by
    have yp : (0:ℝ)<(y:ℝ) := by rw [ycast]; positivity
    have mono : Real.log (y:ℝ)≤Real.log ((y:ℝ)+1) := Real.log_le_log yp (by linarith)
    have val : Real.log (y:ℝ)=(k:ℝ)*Real.log 2 := by rw [ycast,Real.log_pow]
    rw [div_le_iff₀ (by positivity)]
    nlinarith only [mono,val,qr,l2,bpos]
  have ep := Real.exp_pos (2+H)
  have dens : densityTo y E≤8*((b:ℝ)+2)*Real.exp (2+H)/(((j:ℝ)+1)*Real.log 2) := by
    rw [le_div_iff₀ (by positivity)]
    have cross := mul_le_mul_of_nonneg_left ylog dn
    have eq : densityTo y E*(((j:ℝ)+1)*Real.log 2/(8*((b:ℝ)+2)))*(8*((b:ℝ)+2))
        =densityTo y E*(((j:ℝ)+1)*Real.log 2) := by
      field_simp
    nlinarith only [cross,rho,eq,bpos]
  have step : upperConstant*densityTo y E*((j:ℝ)+1)⁻¹
      ≤(8*((b:ℝ)+2)*upperConstant*Real.exp (2+H)/Real.log 2)*(((j:ℝ)+1)^2)⁻¹ := by
    have pre : (0:ℝ)≤upperConstant*((j:ℝ)+1)⁻¹ := by positivity
    have m := mul_le_mul_of_nonneg_left dens pre
    have lhs : upperConstant*((j:ℝ)+1)⁻¹*densityTo y E=upperConstant*densityTo y E*((j:ℝ)+1)⁻¹ := by ring
    have rhs : upperConstant*((j:ℝ)+1)⁻¹*(8*((b:ℝ)+2)*Real.exp (2+H)/(((j:ℝ)+1)*Real.log 2))
        =(8*((b:ℝ)+2)*upperConstant*Real.exp (2+H)/Real.log 2)*(((j:ℝ)+1)^2)⁻¹ := by
      field_simp
    rw [lhs,rhs] at m
    exact m
  apply raw.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [add_mul,one_mul]
  exact add_le_add step le_rfl

/-- The primes of odd exponent above one dyadic level have reciprocal sum of order
`exp H / J`. The bound `H` is for the tall primes up to the cutoff of each block. -/
theorem highMassLocal {n J : ℕ} (b : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (W : Finset ℕ)
    (ws : W⊆oddParts n) {H : ℝ} (big : 18≤J) (deep : 4*(b+2)≤J) (far : ∀p∈W,J≤p.log2)
    (eh : ∀p∈W,(∑q∈(tall n b).filter (fun q=>q≤blockCutoff b p.log2),(q:ℝ)⁻¹)≤H) :
    mass W ≤ (8*((b:ℝ)+2)*upperConstant*Real.exp (2+H)/Real.log 2+1)*(J:ℝ)⁻¹ := by
  classical
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let c := 8*((b:ℝ)+2)*upperConstant*Real.exp (2+H)/Real.log 2+1
  have cpos : 0≤c := by dsimp only [c]; positivity
  let f (j : ℕ) : ℝ := c*(((j:ℝ)+1)^2)⁻¹
  have count (j : ℕ) : ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ)≤(2:ℝ)^j*f j := by
    by_cases non : (W.filter (fun p : ℕ=>p.log2=j)).Nonempty
    · obtain ⟨p,pm⟩ := non
      obtain ⟨pw,hj⟩ := mem_filter.mp pm
      have above : J≤j := hj ▸ far p pw
      have local₁ := eh p pw
      rw [hj] at local₁
      exact highBlock b hn W ws local₁ (big.trans above) (deep.trans above)
    · rw [not_nonempty_iff_eq_empty.mp non,card_empty,Nat.cast_zero]
      positivity
  have first := dyadicSum W (fun p hp=>(oddPart_prime (ws hp)).1.pos) count
  have tail := tailSquares (J:=J) (by omega) (W.image Nat.log2) (by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact far p hp)
  unfold mass
  calc (∑p∈W,((p:ℝ)+1)⁻¹) ≤ ∑j∈W.image Nat.log2,f j := first
    _ = c*∑j∈W.image Nat.log2,(((j:ℝ)+1)^2)⁻¹ := by rw [mul_sum]
    _ ≤ c*(J:ℝ)⁻¹ := mul_le_mul_of_nonneg_left tail cpos

/-- The form of `highMassLocal` with one bound for all the tall primes. -/
theorem highMass {n J : ℕ} (b : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (W : Finset ℕ)
    (ws : W⊆oddParts n) {H : ℝ} (eh : (∑q∈tall n b,(q:ℝ)⁻¹)≤H)
    (big : 18≤J) (deep : 4*(b+2)≤J) (far : ∀p∈W,J≤p.log2) :
    mass W ≤ (8*((b:ℝ)+2)*upperConstant*Real.exp (2+H)/Real.log 2+1)*(J:ℝ)⁻¹ :=
  highMassLocal b hn W ws big deep far (fun _ _=>
    (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _=>by positivity)).trans eh)

/-- The hub ends below one dyadic level, with one fixed sieve cutoff. -/
theorem lowHubMass {n y J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (far : ∀r∈repeats n,2*y^4<r) :
    mass ((hubEnds n).filter (fun p : ℕ=>p.log2<J)) ≤
      (y:ℝ)⁻¹+upperConstant*densityTo y*(1+Real.log ((2*J:ℕ):ℝ))+((2:ℝ)^J)⁻¹ := by
  classical
  let L := (hubEnds n).filter (fun p : ℕ=>p.log2<J)
  have lw : L⊆hubEnds n := filter_subset _ _
  have ws : L⊆simples n := lw.trans (filter_subset _ _)
  have high : ∀p∈L,2*y^4≤p := by
    intro p pl
    have h := far (lop p) (mem_filter.mp (lw pl)).2
    have div := Nat.le_of_dvd (by omega : 0<p+1) (lop_spec p).1
    omega
  have deep : ∀p∈L,y*y≤p+1 := by
    intro p pl
    have lo := high p pl
    have sq : y^2≤y^4 := Nat.pow_le_pow_right yp (by decide)
    rw [pow_two] at sq
    omega
  have cap := cutoffCapacity (y:=y) (n:=n) ∅ (by
    intro q hq le
    have h := far q hq
    have yp4 : y≤y^4 := Nat.le_self_pow (by decide) _
    exfalso
    omega)
  have capped : (∑q∈primesThrough y ∅,n.factorization q)≤y := by
    have sub : primesThrough y ∅⊆Icc 1 y :=
      fun q hq=>mem_Icc.mpr ⟨(throughData hq).1.one_le,(throughData hq).2.2⟩
    have cardle : (primesThrough y ∅).card≤y := by simpa using card_le_card sub
    have tot := sum_le_sum cap
    exact (by simpa using tot : _≤(primesThrough y ∅).card).trans cardle
  have first := windowByCount (J:=2*J) hn yp L ∅ ws high yp deep capped
  have card : L.card≤2^J := by
    have sub : L⊆range (2^J) := by
      intro p pl
      have lt := (mem_filter.mp pl).2
      have pos := (simple_prime (ws pl)).1.pos
      exact mem_range.mpr ((Nat.log2_lt pos.ne').mp lt)
    simpa using card_le_card sub
  have cardR : (L.card:ℝ)≤(2:ℝ)^J := by exact_mod_cast card
  have last : (L.card:ℝ)*((2:ℝ)^(2*J))⁻¹≤((2:ℝ)^J)⁻¹ := by
    have pw : (2:ℝ)^(2*J)=(2:ℝ)^J*(2:ℝ)^J := by rw [two_mul,pow_add]
    have pj : (0:ℝ)<(2:ℝ)^J := by positivity
    rw [pw,mul_inv,←mul_assoc]
    have unit : (L.card:ℝ)*((2:ℝ)^J)⁻¹≤1 := by
      rw [←div_eq_mul_inv,div_le_one pj]
      exact cardR
    have inv : (0:ℝ)≤((2:ℝ)^J)⁻¹ := by positivity
    nlinarith only [unit,inv]
  change mass L≤_
  linarith only [first,last]

/-- **A lower bound for the reciprocal sum of the tall primes, uniform in the level.**
There is an absolute constant `A`. Let `b` be a level. Each unitary perfect number with
binary exponent at least 10 has a repeated odd prime `r` with
`log r ≤ A * (1 + log (b + 2)) * (1 + ∑ 1 / q)`. The sum is over the repeated odd primes
`q` with exponent more than `q ^ b`. -/
theorem tallMassUniform : ∃A : ℕ,∀b n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 →
    ∃r∈repeats n,Real.log r≤A*(1+Real.log ((b:ℝ)+2))*(1+∑q∈tall n b,(q:ℝ)⁻¹) := by
  classical
  obtain ⟨Bg,certificate⟩ := gap_leastRepeatedBound
  let δ : ℝ := Real.log (1+1/10^25)
  have dp : 0<δ := Real.log_pos (by norm_num)
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have e2 := Real.exp_pos 2
  let k₀ : ℝ := 8*upperConstant*Real.exp 2/Real.log 2+1
  have k₀p : 1≤k₀ := by
    have : 0≤8*upperConstant*Real.exp 2/Real.log 2 := by positivity
    dsimp only [k₀]
    linarith only [this]
  let κ : ℝ := 128*k₀/δ+27
  have κp : 27≤κ := by
    have : 0≤128*k₀/δ := by positivity
    dsimp only [κ]
    linarith only [this]
  have lκ : 0≤Real.log κ := Real.log_nonneg (by linarith only [κp])
  let a₀ : ℝ := 320*upperConstant*Real.exp 2*(1+Real.log κ)/δ
  have a₀p : 0≤a₀ := by dsimp only [a₀]; positivity
  let a₂ : ℝ := 5*Real.log (64/δ+2)
  have a₂p : 0≤a₂ := by
    have inner : 0≤64/δ := by positivity
    have : 0≤Real.log (64/δ+2) := Real.log_nonneg (by linarith only [inner])
    dsimp only [a₂]
    linarith only [this]
  obtain ⟨A,large⟩ := exists_nat_gt (a₀+a₂+Bg+5)
  have bgp : (0:ℝ)≤(Bg:ℝ) := by positivity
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
  let c₀ : ℝ := 8*((b:ℝ)+2)*upperConstant*Real.exp 2/Real.log 2+2
  have c₀le : c₀≤((b:ℝ)+2)*k₀ := by
    have base : 0≤8*upperConstant*Real.exp 2/Real.log 2 := by positivity
    have eq : 8*((b:ℝ)+2)*upperConstant*Real.exp 2/Real.log 2
        =((b:ℝ)+2)*(8*upperConstant*Real.exp 2/Real.log 2) := by ring
    dsimp only [c₀,k₀]
    rw [eq]
    linarith only [b2]
  have c₀p : 2≤c₀ := by
    have : 0≤8*((b:ℝ)+2)*upperConstant*Real.exp 2/Real.log 2 := by positivity
    dsimp only [c₀]
    linarith only [this]
  let c₁ : ℝ := 128*c₀/δ+38+8*((b:ℝ)+2)
  have c₁p : 38≤c₁ := by
    have : 0≤128*c₀/δ := by positivity
    dsimp only [c₁]
    linarith only [this,bpos]
  have c₁le : c₁≤((b:ℝ)+2)*κ := by
    have step : 128*c₀/δ≤128*(((b:ℝ)+2)*k₀)/δ := by
      apply div_le_div_of_nonneg_right _ dp.le
      linarith only [c₀le]
    have eq : ((b:ℝ)+2)*κ=128*(((b:ℝ)+2)*k₀)/δ+27*((b:ℝ)+2) := by
      dsimp only [κ]
      ring
    dsimp only [c₁]
    rw [eq]
    linarith only [step,b2]
  have lc₁ : 0≤Real.log c₁ := Real.log_nonneg (by linarith only [c₁p])
  have lc₁le : Real.log c₁≤Real.log ((b:ℝ)+2)+Real.log κ := by
    have c₁pos : (0:ℝ)<c₁ := by linarith only [c₁p]
    have κpos : (0:ℝ)<κ := by linarith only [κp]
    have mono := Real.log_le_log c₁pos c₁le
    rw [Real.log_mul bpos.ne' κpos.ne'] at mono
    exact mono
  let G : ℝ := ∑q∈tall n b,(q:ℝ)⁻¹
  have gn : 0≤G := sum_nonneg (fun q _=>by positivity)
  let t : ℝ := A*lam*(1+G)
  have ap : (5:ℝ)<A := by linarith only [large,a₀p,a₂p,bgp]
  have tA : (A:ℝ)≤t := by
    have one : (A:ℝ)≤A*lam := by nlinarith only [lam1,ap]
    have two : (A:ℝ)*lam≤A*lam*(1+G) := by
      have pos : (0:ℝ)≤A*lam := by nlinarith only [lam1,ap]
      nlinarith only [pos,gn]
    dsimp only [t]
    linarith only [one,two]
  have t5 : 1<t/5 := by linarith only [tA,ap]
  have e5 : 2<Real.exp (t/5) := by
    have := Real.add_one_le_exp (t/5)
    linarith only [this,t5]
  let y := ⌊Real.exp (t/5)⌋₊
  have yle : (y:ℝ)≤Real.exp (t/5) := Nat.floor_le (Real.exp_pos _).le
  have ylt : Real.exp (t/5)<(y:ℝ)+1 := Nat.lt_floor_add_one _
  have y1 : (1:ℝ)<y := by linarith only [e5,ylt]
  have yp : 0<y := by
    have : (0:ℝ)<y := by linarith only [y1]
    exact_mod_cast this
  have ypr : (0:ℝ)<y := by exact_mod_cast yp
  have rfar : ∀r∈repeats n,2*y^4<r := by
    intro r hr
    have lr := far r hr
    change t<Real.log r at lr
    have rp : (0:ℝ)<r := by
      have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
      exact_mod_cast this
    have big : Real.exp t<r := (Real.lt_log_iff_exp_lt rp).mp lr
    have pw : (y:ℝ)^4≤Real.exp (t/5)^4 := pow_le_pow_left₀ ypr.le yle 4
    have prod : Real.exp (t/5)*Real.exp (t/5)^4=Real.exp t := by
      rw [←Real.exp_nat_mul,←Real.exp_add]
      congr 1
      push_cast
      ring
    have e4 : 0<Real.exp (t/5)^4 := by positivity
    have small : (2:ℝ)*(y:ℝ)^4<r := by nlinarith only [pw,prod,e5,e4,big]
    exact_mod_cast small
  let cG : ℝ := 8*((b:ℝ)+2)*upperConstant*Real.exp (2+G)/Real.log 2+2
  have cGp : 2≤cG := by
    have : 0≤8*((b:ℝ)+2)*upperConstant*Real.exp (2+G)/Real.log 2 := by positivity
    dsimp only [cG]
    linarith only [this]
  let J := ⌈64*cG/δ⌉₊+18+4*(b+2)
  have j18 : 18≤J := by dsimp only [J]; omega
  have jdeep : 4*(b+2)≤J := by dsimp only [J]; omega
  have jr : (64*cG/δ:ℝ)≤(J:ℝ) := by
    have := Nat.le_ceil (64*cG/δ)
    dsimp only [J]
    push_cast
    linarith only [this,bpos]
  have jpos : (0:ℝ)<J := by
    have : (0:ℝ)<64*cG/δ := by positivity
    linarith only [this,jr]
  have jupper : (J:ℝ)≤64*cG/δ+19+4*((b:ℝ)+2) := by
    have := Nat.ceil_lt_add_one (show (0:ℝ)≤64*cG/δ by positivity)
    dsimp only [J]
    push_cast
    linarith only [this]
  let L := (hubEnds n).filter (fun p : ℕ=>p.log2<J)
  let U := (hubEnds n).filter (fun p : ℕ=>¬p.log2<J)
  have split : mass L+mass U=mass (hubEnds n) := sum_filter_add_sum_filter_not (hubEnds n) _ _
  have low := lowHubMass (J:=J) hn yp rfar
  change mass L≤_ at low
  have highPart := highMass (J:=J) b hn U
    (((filter_subset _ _).trans (filter_subset _ _)).trans (simples_subset_oddParts n))
    (le_refl G) j18 jdeep
    (fun p hp=>Nat.le_of_not_gt (mem_filter.mp hp).2)
  have ybig : 64/δ+1<(y:ℝ) := by
    have mono : Real.exp (a₂/5)≤Real.exp (t/5) := by
      apply Real.exp_le_exp.mpr
      linarith only [tA,large,a₀p,bgp]
    have val : Real.exp (a₂/5)=64/δ+2 := by
      have pos : (0:ℝ)<64/δ+2 := by positivity
      dsimp only [a₂]
      rw [mul_div_cancel_left₀ _ (by norm_num : (5:ℝ)≠0),Real.exp_log pos]
    linarith only [mono,val,ylt]
  have term1 : (y:ℝ)⁻¹≤δ/64 := by
    rw [inv_le_comm₀ ypr (by positivity)]
    have : (δ/64)⁻¹=64/δ := by rw [inv_div]
    rw [this]
    linarith only [ybig]
  have twoJ : ((2:ℝ)^J)⁻¹≤(J:ℝ)⁻¹ := by
    apply inv_anti₀ jpos
    exact_mod_cast (Nat.lt_two_pow_self (n:=J)).le
  have term3 : (8*((b:ℝ)+2)*upperConstant*Real.exp (2+G)/Real.log 2+1)*(J:ℝ)⁻¹+((2:ℝ)^J)⁻¹≤δ/64 := by
    have sum : (8*((b:ℝ)+2)*upperConstant*Real.exp (2+G)/Real.log 2+1)*(J:ℝ)⁻¹+(J:ℝ)⁻¹=cG*(J:ℝ)⁻¹ := by
      dsimp only [cG]
      ring
    have bound : cG*(J:ℝ)⁻¹≤δ/64 := by
      rw [←div_eq_mul_inv,div_le_iff₀ jpos]
      have := (div_le_iff₀ dp).mp jr
      linarith only [this]
    linarith only [sum,bound,twoJ]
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
  have eG : 1≤Real.exp G := Real.one_le_exp gn
  have cGle : cG≤c₀*Real.exp G := by
    have eq : Real.exp (2+G)=Real.exp 2*Real.exp G := Real.exp_add 2 G
    have base : 0≤8*((b:ℝ)+2)*upperConstant*Real.exp 2/Real.log 2 := by positivity
    dsimp only [cG,c₀]
    rw [eq]
    have : 8*((b:ℝ)+2)*upperConstant*(Real.exp 2*Real.exp G)/Real.log 2
        =(8*((b:ℝ)+2)*upperConstant*Real.exp 2/Real.log 2)*Real.exp G := by ring
    rw [this]
    nlinarith only [eG,base]
  have twoJle : ((2*J:ℕ):ℝ)≤c₁*Real.exp G := by
    have step : (64*cG/δ:ℝ)≤64*(c₀*Real.exp G)/δ := by
      apply div_le_div_of_nonneg_right _ dp.le
      linarith only [cGle]
    have expand : c₁*Real.exp G=128*(c₀*Real.exp G)/δ+38*Real.exp G+8*((b:ℝ)+2)*Real.exp G := by
      dsimp only [c₁]
      ring
    push_cast
    rw [expand]
    have half : (128*(c₀*Real.exp G)/δ:ℝ)=2*(64*(c₀*Real.exp G)/δ) := by ring
    have scale : 8*((b:ℝ)+2)≤8*((b:ℝ)+2)*Real.exp G := by nlinarith only [eG,bpos]
    linarith only [jupper,step,eG,half,scale]
  have logJ : Real.log ((2*J:ℕ):ℝ)≤Real.log c₁+G := by
    have pos : (0:ℝ)<((2*J:ℕ):ℝ) := by
      push_cast
      linarith only [jpos]
    have mono := Real.log_le_log pos twoJle
    have c₁pos : (0:ℝ)<c₁ := by linarith only [c₁p]
    rw [Real.log_mul c₁pos.ne' (Real.exp_pos G).ne',Real.log_exp] at mono
    exact mono
  have term2 : upperConstant*densityTo y*(1+Real.log ((2*J:ℕ):ℝ))≤δ/64 := by
    have factor : 1+Real.log ((2*J:ℕ):ℝ)≤(1+Real.log κ)*lam*(1+G) := by
      have first : 1+Real.log ((2*J:ℕ):ℝ)≤1+Real.log κ+Real.log ((b:ℝ)+2)+G := by
        linarith only [logJ,lc₁le]
      have prod : 1+Real.log κ+Real.log ((b:ℝ)+2)≤(1+Real.log κ)*lam := by
        dsimp only [lam]
        nlinarith only [lκ,lb]
      have one : 1≤(1+Real.log κ)*lam := by nlinarith only [lκ,lam1]
      have extra := mul_nonneg (sub_nonneg.mpr one) gn
      linarith only [first,prod,extra]
    have fpos : 0≤1+Real.log ((2*J:ℕ):ℝ) := by
      have one : (1:ℝ)≤((2*J:ℕ):ℝ) := by
        have : 1≤2*J := by omega
        exact_mod_cast this
      have := Real.log_nonneg one
      linarith only [this]
    have ud : upperConstant*densityTo y≤upperConstant*(5*Real.exp 2/t) :=
      mul_le_mul_of_nonneg_left dens up
    have udn : 0≤upperConstant*(5*Real.exp 2/t) := by positivity
    have chain := mul_le_mul ud factor fpos udn
    have value : upperConstant*(5*Real.exp 2/t)*((1+Real.log κ)*lam*(1+G))
        =5*upperConstant*Real.exp 2*(1+Real.log κ)/A := by
      have an : (A:ℝ)≠0 := by linarith only [ap]
      have gp : (1+G)≠0 := by linarith only [gn]
      have ln : lam≠0 := by linarith only [lam1]
      dsimp only [t]
      field_simp
    have alarge : a₀<A := by linarith only [large,a₂p,bgp]
    have final : 5*upperConstant*Real.exp 2*(1+Real.log κ)/A≤δ/64 := by
      have apos : (0:ℝ)<A := by linarith only [ap]
      rw [div_le_iff₀ apos]
      have key := (div_lt_iff₀ dp).mp alarge
      linarith only [key]
    linarith only [chain,value,final]
  have squares := SquareDivisorTail.reciprocalSquares yp (repeats n) (fun r hr=>by
    have h := rfar r hr
    have yp4 : y≤y^4 := Nat.le_self_pow (by decide) _
    omega)
  have sqsmall : (2:ℝ)/(y:ℝ)≤2*(δ/64) := by
    rw [div_eq_mul_inv]
    linarith only [term1]
  have total := contribution_le_exp hn
  have close : Close n := by
    unfold Close
    apply total.trans
    have expo : (∑p∈repeats n,1/(p:ℝ)^2)+4*mass (hubEnds n)≤δ := by
      linarith only [squares,sqsmall,split,low,highPart,term1,term2,term3,dp]
    apply (Real.exp_le_exp.mpr expo).trans_eq
    exact Real.exp_log (by norm_num)
  obtain ⟨r,hr,small⟩ := certificate n hn ten close
  have lr := far r hr
  change t<Real.log r at lr
  have rp : (0:ℝ)<r := by
    have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
    exact_mod_cast this
  have lg := Real.log_le_sub_one_of_pos rp
  have sr : (r:ℝ)≤Bg := by exact_mod_cast small
  linarith only [lr,lg,sr,tA,large,a₀p,a₂p]

/-- The form of `tallMassUniform` for one fixed level. -/
theorem tallMassLower (b : ℕ) : ∃A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → ∃r∈repeats n,Real.log r≤A*(1+∑q∈tall n b,(q:ℝ)⁻¹) := by
  obtain ⟨A,bound⟩ := tallMassUniform
  refine ⟨⌈(A:ℝ)*(1+Real.log ((b:ℝ)+2))⌉₊,fun n hn ten=>?_⟩
  obtain ⟨r,hr,le⟩ := bound b n hn ten
  refine ⟨r,hr,le.trans ?_⟩
  have gn : 0≤1+∑q∈tall n b,(q:ℝ)⁻¹ := by
    have : 0≤∑q∈tall n b,(q:ℝ)⁻¹ := sum_nonneg (fun q _=>by positivity)
    linarith only [this]
  exact mul_le_mul_of_nonneg_right (Nat.le_ceil _) gn

/-- **Bounded exponent ratios.** There is an absolute constant `A`. Let `n` be a unitary
perfect number with binary exponent at least 10. If each repeated odd prime `q` has
exponent at most `q ^ b`, then some repeated odd prime is at most `(3 * (b + 2)) ^ A`. -/
theorem boundedRatio : ∃A : ℕ,∀b n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    (∀q∈repeats n,n.factorization q≤q^b) → ∃r∈repeats n,r≤(3*(b+2))^A := by
  obtain ⟨A,bound⟩ := tallMassUniform
  refine ⟨A,fun b n hn ten short=>?_⟩
  obtain ⟨r,hr,le⟩ := bound b n hn ten
  have none : tall n b=∅ := by
    apply filter_false_of_mem
    intro q hq
    exact Nat.not_lt.mpr (short q hq)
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

/-- **A lower bound for the reciprocal sum of the repeated primes.** There is an absolute
constant `A`. Each unitary perfect number with binary exponent at least 10 has a repeated
odd prime `r` with `log r ≤ A * (1 + ∑ 1 / q)`. The sum is over the repeated odd primes. -/
theorem hubMassLower : ∃A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    ∃r∈repeats n,Real.log r≤A*(1+∑q∈repeats n,(q:ℝ)⁻¹) := by
  obtain ⟨A,bound⟩ := tallMassLower 0
  refine ⟨A,fun n hn ten=>?_⟩
  have h := bound n hn ten
  rw [tall_zero] at h
  exact h

/-- The number of repeated odd primes is at least `r * (log r / A - 1)` for some repeated
odd prime `r`. -/
theorem repeatedCountLower : ∃A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → 10≤n.factorization 2 →
    ∃r∈repeats n,(r:ℝ)*Real.log r≤A*((r:ℝ)+(repeats n).card) := by
  classical
  obtain ⟨A,bound⟩ := hubMassLower
  refine ⟨A,fun n hn ten=>?_⟩
  obtain ⟨r₀,hr₀,_⟩ := bound n hn ten
  obtain ⟨s,hs,least⟩ := exists_min_image (repeats n) id ⟨r₀,hr₀⟩
  obtain ⟨r,hr,lr⟩ := bound n hn ten
  refine ⟨s,hs,?_⟩
  have sp : (0:ℝ)<s := by
    have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hs).1).pos
    exact_mod_cast this
  have sr : (s:ℝ)≤r := by exact_mod_cast least r hr
  have logs : Real.log s≤Real.log r := Real.log_le_log sp sr
  have each : ∀q∈repeats n,(q:ℝ)⁻¹≤(s:ℝ)⁻¹ := by
    intro q hq
    apply inv_anti₀ sp
    exact_mod_cast least q hq
  have sum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at sum
  have an : (0:ℝ)≤A := by positivity
  have chain : Real.log s≤A*(1+((repeats n).card:ℝ)*(s:ℝ)⁻¹) :=
    (logs.trans lr).trans (mul_le_mul_of_nonneg_left (by linarith only [sum]) an)
  have scaled := mul_le_mul_of_nonneg_left chain sp.le
  have value : (s:ℝ)*(A*(1+((repeats n).card:ℝ)*(s:ℝ)⁻¹))=A*((s:ℝ)+(repeats n).card) := by
    field_simp
  rw [value] at scaled
  exact scaled

/-- **The raw sieve inequality.** There are absolute constants `B` and `c > 0`. Let `n` be a
unitary perfect number with binary exponent at least 10 and with each repeated odd prime
above `B`. Then the dyadic blocks `j` of the hub ends satisfy `c ≤ ∑ D j / (j + 1)`.
Here `D j` is the product of `1 - 1 / q` over the odd primes `q` up to the cutoff of the
block that are not tall at level `b`. The constants do not depend on `b`. -/
theorem rawProfile : ∃B : ℕ,∃c : ℝ,0<c ∧ ∀b n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → (∀r∈repeats n,B<r) →
    c≤∑j∈(hubEnds n).image Nat.log2,densityTo (blockCutoff b j) (tall n b)*((j:ℝ)+1)⁻¹ := by
  classical
  obtain ⟨Bg,certificate⟩ := gap_leastRepeatedBound
  let δ : ℝ := Real.log (1+1/10^25)
  have dp : 0<δ := Real.log_pos (by norm_num)
  have up : 0<upperConstant := by dsimp [upperConstant]; positivity
  let J := ⌈16/δ⌉₊+18
  have j18 : 18≤J := by dsimp only [J]; omega
  have jr : (16/δ:ℝ)≤(J:ℝ) := by
    have := Nat.le_ceil (16/δ)
    dsimp only [J]
    push_cast
    linarith only [this]
  have jpos : (0:ℝ)<J := by
    have : (0:ℝ)<16/δ := by positivity
    linarith only [this,jr]
  have jinv : (J:ℝ)⁻¹≤δ/16 := by
    rw [inv_le_comm₀ jpos (by positivity)]
    have : (δ/16)⁻¹=16/δ := by rw [inv_div]
    rw [this]
    exact jr
  refine ⟨max Bg (2^J),δ/(16*upperConstant),by positivity,?_⟩
  intro b n hn ten high
  have hi (r : ℕ) (hr : r∈repeats n) : 2^J<r := (le_max_right Bg (2^J)).trans_lt (high r hr)
  have ws : hubEnds n⊆simples n := filter_subset _ _
  have far : ∀p∈hubEnds n,J≤p.log2 := by
    intro p pw
    have h := hi (lop p) (mem_filter.mp pw).2
    have div := Nat.le_of_dvd (by omega : 0<p+1) (lop_spec p).1
    have pos := (simple_prime (ws pw)).1.pos
    have lower : 2^J≤p := by omega
    exact (Nat.le_log2 pos.ne').mpr lower
  let f (j : ℕ) : ℝ :=
    upperConstant*densityTo (blockCutoff b j) (tall n b)*((j:ℝ)+1)⁻¹+(((j:ℝ)+1)^2)⁻¹
  have count (j : ℕ) : (((hubEnds n).filter (fun p : ℕ=>p.log2=j)).card:ℝ)≤(2:ℝ)^j*f j := by
    by_cases hj : J≤j
    · exact rawBlock b hn (hubEnds n) (ws.trans (simples_subset_oddParts n)) (j18.trans hj)
    · have empty : (hubEnds n).filter (fun p : ℕ=>p.log2=j)=∅ := by
        apply filter_false_of_mem
        intro p hp eq
        exact hj (eq ▸ far p hp)
      rw [empty,card_empty,Nat.cast_zero]
      have dn := densityTo_nonneg (blockCutoff b j) (tall n b)
      have : 0≤f j := by dsimp only [f]; positivity
      positivity
  have first := dyadicSum (hubEnds n) (fun p hp=>(simple_prime (ws hp)).1.pos) count
  change mass (hubEnds n)≤_ at first
  have tail := tailSquares (J:=J) (by omega) ((hubEnds n).image Nat.log2) (by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact far p hp)
  have expand : (∑j∈(hubEnds n).image Nat.log2,f j)
      =upperConstant*(∑j∈(hubEnds n).image Nat.log2,densityTo (blockCutoff b j) (tall n b)*((j:ℝ)+1)⁻¹)
        +∑j∈(hubEnds n).image Nat.log2,(((j:ℝ)+1)^2)⁻¹ := by
    dsimp only [f]
    rw [sum_add_distrib,mul_sum]
    congr 1
    apply sum_congr rfl
    intro j _
    ring
  have jp : 0<2^J := by positivity
  have squares := SquareDivisorTail.reciprocalSquares jp (repeats n) (fun r hr=>(hi r hr).le)
  have sqsmall : (2:ℝ)/((2^J:ℕ):ℝ)≤δ/8 := by
    have big : (J:ℝ)≤((2^J:ℕ):ℝ) := by exact_mod_cast (Nat.lt_two_pow_self (n:=J)).le
    have pos : (0:ℝ)<((2^J:ℕ):ℝ) := by exact_mod_cast jp
    rw [div_le_iff₀ pos]
    have := (div_le_iff₀ dp).mp jr
    nlinarith only [big,this,dp]
  have total := contribution_le_exp hn
  by_contra! short
  have close : Close n := by
    unfold Close
    apply total.trans
    have scaled := mul_lt_mul_of_pos_left short up
    have val : upperConstant*(δ/(16*upperConstant))=δ/16 := by
      field_simp
    rw [val] at scaled
    have expo : (∑p∈repeats n,1/(p:ℝ)^2)+4*mass (hubEnds n)≤δ := by
      linarith only [squares,sqsmall,first,expand,tail,jinv,scaled,dp]
    apply (Real.exp_le_exp.mpr expo).trans_eq
    exact Real.exp_log (by norm_num)
  obtain ⟨r,hr,small⟩ := certificate n hn ten close
  exact (not_lt_of_ge (small.trans (le_max_left Bg (2^J)))) (high r hr)

#print axioms tallMassUniform
#print axioms tallMassLower
#print axioms boundedRatio
#print axioms hubMassLower
#print axioms repeatedCountLower
#print axioms rawProfile
end Erdos1052.RepeatedMassSieve.HubGap
