import HubMassLower1052

/-! Some repeated odd prime of a unitary perfect number is at most a fixed power of the
logarithm of the number of repeated odd primes. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open Erdos1052.PrimeSieve (upperConstant)

/-- A Chebyshev bound from the sieve with no sieve prime: the reciprocal sum of a finite set
of primes is at most `2 U (1 + log J) + 2 #W / 2 ^ J`. -/
theorem primeReciprocal (W : Finset ℕ) (pr : ∀p∈W,p.Prime) (J : ℕ) :
    (∑q∈W,(q:ℝ)⁻¹) ≤ 2*(upperConstant*(1+Real.log J))+2*((W.card:ℝ)*((2:ℝ)^J)⁻¹) := by
  classical
  let L := W.filter (fun p : ℕ=>p.log2<J)
  let T := W.filter (fun p : ℕ=>¬p.log2<J)
  have lw : L⊆W := filter_subset _ _
  have tw : T⊆W := filter_subset _ _
  have low := avoidedMass (y:=0) (J:=J) L ∅ (fun p hp=>pr p (lw hp)) (fun p _=>by simp)
    (fun p hp=>(mem_filter.mp hp).2) (by
      intro p _ q hq
      have := (throughData hq).2.2
      have two := (throughData hq).1.two_le
      omega)
  have one : densityTo 0 ∅=1 := by
    unfold densityTo
    apply prod_eq_one
    intro q hq
    have := (throughData hq).2.2
    have two := (throughData hq).1.two_le
    omega
  rw [one,mul_one] at low
  have high : mass T≤(T.card:ℝ)*((2:ℝ)^J)⁻¹ := by
    unfold mass
    have each : ∀p∈T,((p:ℝ)+1)⁻¹≤((2:ℝ)^J)⁻¹ := by
      intro p hp
      have above : J≤p.log2 := Nat.le_of_not_gt (mem_filter.mp hp).2
      have pos := (pr p (tw hp)).pos
      have lower := (Nat.pow_le_pow_right (by decide : 0<2) above).trans (Nat.log2_self_le pos.ne')
      apply inv_anti₀ (by positivity)
      have cast : ((2^J:ℕ):ℝ)≤(p:ℝ) := by exact_mod_cast lower
      push_cast at cast
      linarith only [cast]
    have sum := sum_le_sum each
    rw [sum_const,nsmul_eq_mul] at sum
    exact sum
  have tcard : (T.card:ℝ)≤(W.card:ℝ) := by exact_mod_cast card_le_card tw
  have inv : (0:ℝ)≤((2:ℝ)^J)⁻¹ := by positivity
  have split : mass L+mass T=mass W := sum_filter_add_sum_filter_not W _ _
  have double : (∑q∈W,(q:ℝ)⁻¹)≤2*mass W := by
    unfold mass
    rw [mul_sum]
    apply sum_le_sum
    intro q hq
    have qp : (1:ℝ)≤q := by exact_mod_cast (pr q hq).one_le
    rw [inv_eq_one_div,inv_eq_one_div,←mul_div_assoc,div_le_div_iff₀ (by linarith) (by linarith)]
    linarith only [qp]
  have hi2 := mul_le_mul_of_nonneg_right tcard inv
  linarith only [double,split,low,high,hi2]

/-- Some repeated odd prime is at most a fixed power of the logarithm of the number of
repeated odd primes. -/
theorem leastRepeatedByCount : ∃K : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → ∃r∈repeats n,r≤(((repeats n).card+2).log2+2)^K := by
  classical
  obtain ⟨A,bound⟩ := hubMassLower
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let K := ⌈(A:ℝ)*(3+2*upperConstant)/Real.log 2+2*A*upperConstant⌉₊
  refine ⟨K,fun n hn ten=>?_⟩
  obtain ⟨r,hr,le⟩ := bound n hn ten
  refine ⟨r,hr,?_⟩
  let m := (repeats n).card
  let J := (m+2).log2+1
  have primes : ∀p∈repeats n,p.Prime := fun p hp=>Nat.prime_of_mem_primeFactors (mem_repeats.mp hp).1
  have recip := primeReciprocal (repeats n) primes J
  have big : m+2<2^J := Nat.lt_log2_self
  have tail : (m:ℝ)*((2:ℝ)^J)⁻¹≤1 := by
    have pj : (0:ℝ)<(2:ℝ)^J := by positivity
    rw [←div_eq_mul_inv,div_le_one pj]
    have cast : ((m+2:ℕ):ℝ)<((2^J:ℕ):ℝ) := by exact_mod_cast big
    push_cast at cast
    linarith only [cast]
  let X : ℝ := (((m+2).log2+2:ℕ):ℝ)
  have xj : (J:ℝ)≤X := by
    dsimp only [X,J]
    push_cast
    linarith
  have jpos : (0:ℝ)<J := by
    dsimp only [J]
    push_cast
    positivity
  have x2 : (2:ℝ)≤X := by
    dsimp only [X]
    push_cast
    have : (0:ℝ)≤((m+2).log2:ℝ) := by positivity
    linarith only [this]
  have xpos : (0:ℝ)<X := by linarith only [x2]
  have logJ : Real.log J≤Real.log X := Real.log_le_log jpos xj
  have logX : Real.log 2≤Real.log X := Real.log_le_log (by norm_num) x2
  have an : (0:ℝ)≤A := by positivity
  have total : (∑q∈repeats n,(q:ℝ)⁻¹)≤2*upperConstant*(1+Real.log X)+2 := by
    have mono : upperConstant*(1+Real.log J)≤upperConstant*(1+Real.log X) :=
      mul_le_mul_of_nonneg_left (by linarith only [logJ]) up
    change (∑q∈repeats n,(q:ℝ)⁻¹)≤2*(upperConstant*(1+Real.log J))+2*((m:ℝ)*((2:ℝ)^J)⁻¹) at recip
    linarith only [recip,mono,tail]
  have step : Real.log r≤(A:ℝ)*(3+2*upperConstant)+2*A*upperConstant*Real.log X := by
    have chain := le.trans (mul_le_mul_of_nonneg_left (by linarith only [total] :
      1+(∑q∈repeats n,(q:ℝ)⁻¹)≤3+2*upperConstant*(1+Real.log X)) an)
    have eq : (A:ℝ)*(3+2*upperConstant*(1+Real.log X))
        =(A:ℝ)*(3+2*upperConstant)+2*A*upperConstant*Real.log X := by ring
    linarith only [chain,eq]
  have kge : (A:ℝ)*(3+2*upperConstant)/Real.log 2+2*A*upperConstant≤(K:ℝ) := Nat.le_ceil _
  have first : (A:ℝ)*(3+2*upperConstant)≤(A:ℝ)*(3+2*upperConstant)/Real.log 2*Real.log X := by
    have base : 0≤(A:ℝ)*(3+2*upperConstant)/Real.log 2 := by positivity
    have scaled := mul_le_mul_of_nonneg_left logX base
    have eq : (A:ℝ)*(3+2*upperConstant)/Real.log 2*Real.log 2=(A:ℝ)*(3+2*upperConstant) := by
      field_simp
    linarith only [scaled,eq]
  have lxpos : 0≤Real.log X := by linarith only [logX,l2]
  have final : Real.log r≤(K:ℝ)*Real.log X := by
    have scaled := mul_le_mul_of_nonneg_right kge lxpos
    have eq : ((A:ℝ)*(3+2*upperConstant)/Real.log 2+2*A*upperConstant)*Real.log X
        =(A:ℝ)*(3+2*upperConstant)/Real.log 2*Real.log X+2*A*upperConstant*Real.log X := by ring
    linarith only [step,first,scaled,eq]
  have rp : (0:ℝ)<r := by
    have := (primes r hr).pos
    exact_mod_cast this
  have size : (r:ℝ)≤X^K := by
    rw [←Real.log_le_log_iff rp (by positivity),Real.log_pow]
    exact final
  have cast : (r:ℝ)≤((((m+2).log2+2)^K:ℕ):ℝ) := by
    push_cast
    dsimp only [X] at size
    push_cast at size
    exact size
  exact_mod_cast cast

/-- Some repeated odd prime is at most a power of the logarithm of the number of tall primes
at level `b`. The exponent grows like the logarithm of `b`. -/
theorem leastRepeatedByTallCount : ∃K : ℕ,∀b n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 →
    ∃r∈repeats n,r≤(((tall n b).card+2).log2+2)^(K*((b+2).log2+1)) := by
  classical
  obtain ⟨A,bound⟩ := tallMassUniform
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  have l2le : Real.log 2≤1 := by
    have := Real.log_two_lt_d9
    linarith only [this]
  let c : ℝ := (3+2*upperConstant)/Real.log 2+2*upperConstant
  have cp : 0≤c := by dsimp only [c]; positivity
  let K := ⌈2*(A:ℝ)*c⌉₊
  refine ⟨K,fun b n hn ten=>?_⟩
  obtain ⟨r,hr,le⟩ := bound b n hn ten
  refine ⟨r,hr,?_⟩
  let m := (tall n b).card
  let J := (m+2).log2+1
  have primes : ∀p∈tall n b,p.Prime :=
    fun p hp=>Nat.prime_of_mem_primeFactors (mem_repeats.mp (mem_filter.mp hp).1).1
  have recip := primeReciprocal (tall n b) primes J
  have big : m+2<2^J := Nat.lt_log2_self
  have tail : (m:ℝ)*((2:ℝ)^J)⁻¹≤1 := by
    have pj : (0:ℝ)<(2:ℝ)^J := by positivity
    rw [←div_eq_mul_inv,div_le_one pj]
    have cast : ((m+2:ℕ):ℝ)<((2^J:ℕ):ℝ) := by exact_mod_cast big
    push_cast at cast
    linarith only [cast]
  let X : ℝ := (((m+2).log2+2:ℕ):ℝ)
  have xj : (J:ℝ)≤X := by
    dsimp only [X,J]
    push_cast
    linarith
  have jpos : (0:ℝ)<J := by
    dsimp only [J]
    push_cast
    positivity
  have x2 : (2:ℝ)≤X := by
    dsimp only [X]
    push_cast
    have : (0:ℝ)≤((m+2).log2:ℝ) := by positivity
    linarith only [this]
  have xpos : (0:ℝ)<X := by linarith only [x2]
  have logJ : Real.log J≤Real.log X := Real.log_le_log jpos xj
  have logX : Real.log 2≤Real.log X := Real.log_le_log (by norm_num) x2
  have lxpos : 0≤Real.log X := by linarith only [logX,l2]
  have an : (0:ℝ)≤A := by positivity
  have total : 1+(∑q∈tall n b,(q:ℝ)⁻¹)≤c*Real.log X := by
    have mono : upperConstant*(1+Real.log J)≤upperConstant*(1+Real.log X) :=
      mul_le_mul_of_nonneg_left (by linarith only [logJ]) up
    change (∑q∈tall n b,(q:ℝ)⁻¹)≤2*(upperConstant*(1+Real.log J))+2*((m:ℝ)*((2:ℝ)^J)⁻¹) at recip
    have first : (3+2*upperConstant)≤(3+2*upperConstant)/Real.log 2*Real.log X := by
      have base : 0≤(3+2*upperConstant)/Real.log 2 := by positivity
      have scaled := mul_le_mul_of_nonneg_left logX base
      have eq : (3+2*upperConstant)/Real.log 2*Real.log 2=3+2*upperConstant := by field_simp
      linarith only [scaled,eq]
    have eq : c*Real.log X=(3+2*upperConstant)/Real.log 2*Real.log X+2*upperConstant*Real.log X := by
      dsimp only [c]
      ring
    linarith only [recip,mono,tail,first,eq]
  let L := (b+2).log2+1
  have bbig : b+2<2^L := Nat.lt_log2_self
  have lge : 2≤L := by
    have pos : 1≤(b+2).log2 := by
      rw [Nat.le_log2 (by omega)]
      omega
    dsimp only [L]
    omega
  have lr2 : (2:ℝ)≤L := by exact_mod_cast lge
  have logb : Real.log ((b:ℝ)+2)≤(L:ℝ)*Real.log 2 := by
    have cast : ((b+2:ℕ):ℝ)≤((2^L:ℕ):ℝ) := by exact_mod_cast bbig.le
    push_cast at cast
    have mono := Real.log_le_log (by positivity) cast
    rw [Real.log_pow] at mono
    exact mono
  have lam : 1+Real.log ((b:ℝ)+2)≤2*(L:ℝ) := by nlinarith only [logb,lr2,l2le,l2]
  have tpos : 0≤1+∑q∈tall n b,(q:ℝ)⁻¹ := by
    have : 0≤∑q∈tall n b,(q:ℝ)⁻¹ := sum_nonneg (fun q _=>by positivity)
    linarith only [this]
  have lampos : 0≤1+Real.log ((b:ℝ)+2) := by
    have : 0≤Real.log ((b:ℝ)+2) := Real.log_nonneg (by
      have : (0:ℝ)≤(b:ℝ) := by positivity
      linarith only [this])
    linarith only [this]
  have step : Real.log r≤(A:ℝ)*(2*(L:ℝ))*(c*Real.log X) := by
    apply le.trans
    have one : (A:ℝ)*(1+Real.log ((b:ℝ)+2))≤(A:ℝ)*(2*(L:ℝ)) := mul_le_mul_of_nonneg_left lam an
    exact mul_le_mul one total tpos (by positivity)
  have kge : 2*(A:ℝ)*c≤(K:ℝ) := Nat.le_ceil _
  have final : Real.log r≤((K*L:ℕ):ℝ)*Real.log X := by
    have lpos : (0:ℝ)≤(L:ℝ)*Real.log X := by positivity
    have scaled := mul_le_mul_of_nonneg_right kge lpos
    push_cast
    have eq : (A:ℝ)*(2*(L:ℝ))*(c*Real.log X)=2*(A:ℝ)*c*((L:ℝ)*Real.log X) := by ring
    have eq2 : (K:ℝ)*((L:ℝ)*Real.log X)=(K:ℝ)*(L:ℝ)*Real.log X := by ring
    linarith only [step,scaled,eq,eq2]
  have rp : (0:ℝ)<r := by
    have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
    exact_mod_cast this
  have size : (r:ℝ)≤X^(K*L) := by
    rw [←Real.log_le_log_iff rp (by positivity),Real.log_pow]
    exact final
  have cast : (r:ℝ)≤((((m+2).log2+2)^(K*L):ℕ):ℝ) := by
    push_cast
    dsimp only [X] at size
    push_cast at size
    exact size
  exact_mod_cast cast

#print axioms primeReciprocal
#print axioms leastRepeatedByCount
#print axioms leastRepeatedByTallCount
end Erdos1052.RepeatedMassSieve.HubGap
