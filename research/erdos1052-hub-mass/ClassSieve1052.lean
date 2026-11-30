import VerifiedUpperSieve1052

/-! The upper-bound sieve for primes in a dyadic block that avoid one residue class modulo
each prime of a set. The class `ρ q` is arbitrary. The proof is the proof of `sieveUpper`,
where the class is `q - 1`. -/
namespace Erdos1052.ClassSieve
open Finset FableSieveTail1052
open Erdos1052.PrimeSieve (normalizer finiteSieve halfNormalizer primeLogMoment sieveIndex
  smallPrimes smallData freePart density densityPos tailCorrection trunc modulus upperConstant)

def badResidues (Q : Finset ℕ) (ρ : ℕ→ℕ) (q : ℕ) : Finset ℕ := if q∈Q then {0,ρ q} else {0}
noncomputable def odds (Q : Finset ℕ) (ρ : ℕ→ℕ) (q : ℕ) : ℝ :=
  (badResidues Q ρ q).card/((q:ℝ)-(badResidues Q ρ q).card)
noncomputable def score (Q : Finset ℕ) (ρ : ℕ→ℕ) (q x : ℕ) : ℝ :=
  if x∈badResidues Q ρ q then -1 else odds Q ρ q

theorem badData (Q : Finset ℕ) (ρ : ℕ→ℕ) {q : ℕ} (ql : 5≤q) (hρ : q∈Q → 0<ρ q ∧ ρ q<q) :
    badResidues Q ρ q⊆range q ∧
    1≤(badResidues Q ρ q).card ∧ (badResidues Q ρ q).card≤2 := by
  by_cases h : q∈Q
  · obtain ⟨pos,lt⟩ := hρ h
    have nz : 0≠ρ q := by omega
    simp [badResidues,h,nz,insert_subset_iff,mem_range]
    omega
  · simp [badResidues,h,mem_range]
    omega

theorem oddsData (Q : Finset ℕ) (ρ : ℕ→ℕ) {q : ℕ} (ql : 5≤q) (hρ : q∈Q → 0<ρ q ∧ ρ q<q) :
    0≤odds Q ρ q ∧ odds Q ρ q≤1 ∧
    odds Q ρ q/(1+odds Q ρ q)=(badResidues Q ρ q).card/(q:ℝ) := by
  obtain ⟨_,lo,hi⟩ := badData Q ρ ql hρ
  set k := (badResidues Q ρ q).card
  have kr : (k:ℝ)≤2 := by exact_mod_cast hi
  have qr : (5:ℝ)≤q := by exact_mod_cast ql
  have den : 0<(q:ℝ)-k := by linarith
  have pos : 0≤odds Q ρ q := div_nonneg (Nat.cast_nonneg _) den.le
  refine ⟨pos,(div_le_one den).mpr (by linarith),?_⟩
  have nz : (q:ℝ)≠0 := by linarith
  unfold odds
  change ((k:ℝ)/(q-k))/(1+k/(q-k))=k/q
  field_simp
  ring

theorem localMoments (Q : Finset ℕ) (ρ : ℕ→ℕ) {q : ℕ} (ql : 5≤q)
    (hρ : q∈Q → 0<ρ q ∧ ρ q<q) :
    (∀x,|score Q ρ q x|≤1) ∧ (∑i∈range q,score Q ρ q i)=0 ∧
    (∑i∈range q,score Q ρ q i^2)=(q:ℝ)*odds Q ρ q := by
  let B := badResidues Q ρ q
  let k := B.card
  let a := odds Q ρ q
  obtain ⟨inc,lo,hi⟩ := badData Q ρ ql hρ
  obtain ⟨pos,up,_⟩ := oddsData Q ρ ql hρ
  have wc : ((range q\B).card:ℝ)=(q:ℝ)-k := by
    rw [card_sdiff_of_subset inc,card_range,Nat.cast_sub (by omega)]
  have den : 0<(q:ℝ)-k := by
    have := (by exact_mod_cast ql : (5:ℝ)≤q)
    have := (by exact_mod_cast hi : (k:ℝ)≤2)
    linarith
  have eq : ((q:ℝ)-k)*a=k := by dsimp [a,odds,k,B] at *; field_simp
  refine ⟨fun x=>?_,?_,?_⟩
  · unfold score
    split <;> simp [abs_of_nonneg pos,up]
  · rw [←sum_sdiff inc (f:=score Q ρ q)]
    have inB (i : ℕ) (h : i∈B) : score Q ρ q i= -1 := if_pos h
    have outB (i : ℕ) (h : i∈range q\B) : score Q ρ q i=a := if_neg (mem_sdiff.mp h).2
    rw [sum_congr rfl outB,sum_congr rfl inB]
    simp only [sum_const,nsmul_eq_mul,wc]
    change ((q:ℝ)-k)*a+k*(-1)=0
    linarith
  · rw [←sum_sdiff inc (f:=fun i=>(score Q ρ q i)^2)]
    have inB (i : ℕ) (h : i∈B) : score Q ρ q i^2=1 := by rw [score,if_pos h]; norm_num
    have outB (i : ℕ) (h : i∈range q\B) : score Q ρ q i^2=a^2 := by
      rw [score,if_neg (mem_sdiff.mp h).2]
    rw [sum_congr rfl outB,sum_congr rfl inB]
    simp only [sum_const,nsmul_eq_mul,wc,mul_one]
    change ((q:ℝ)-k)*a^2+k=q*a
    nlinarith [congrArg (·*a) eq]

theorem sieveDenominator (P Q : Finset ℕ) (ρ : ℕ→ℕ) {b : ℕ} (bp : 0<b)
    (ps : ∀q∈P,q.Prime ∧ 5≤q ∧ q≤2^b) (hρ : ∀q∈Q,0<ρ q ∧ ρ q<q) :
    (∏q∈P,(1+odds Q ρ q)) ≤ 2*normalizer P (2^(16*b)) (odds Q ρ) := by
  have zp : 0<(2:ℕ)^b := by positivity
  apply halfNormalizer (one_lt_pow₀ (by decide) (by omega)) (fun q hq=>(ps q hq).1)
    (fun q hq=>(oddsData Q ρ (ps q hq).2.1 (hρ q)).1)
  have each (q : ℕ) (hq : q∈P) :
      odds Q ρ q/(1+odds Q ρ q)*Real.log q ≤ 2*(Real.log q/(q:ℝ)) := by
    rw [(oddsData Q ρ (ps q hq).2.1 (hρ q)).2.2]
    have kr : ((badResidues Q ρ q).card:ℝ)≤2 := by
      exact_mod_cast (badData Q ρ (ps q hq).2.1 (hρ q)).2.2
    have qr : (0:ℝ)<q := Nat.cast_pos.mpr (ps q hq).1.pos
    have logpos := Real.log_nonneg (by exact_mod_cast (ps q hq).1.one_le : 1≤(q:ℝ))
    rw [div_mul_eq_mul_div,←mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right kr logpos) qr.le
  have h := sum_le_sum each
  rw [←mul_sum] at h
  have le := primeLogMoment zp P (fun q hq=>⟨(ps q hq).1,(ps q hq).2.2⟩)
  push_cast at le ⊢
  rw [Real.log_pow] at le ⊢
  push_cast
  nlinarith only [h,le,mul_nonneg (Nat.cast_nonneg b) (Real.log_nonneg (by norm_num : (1:ℝ)≤2))]

theorem survivors (j : ℕ) (Q W : Finset ℕ) (ρ : ℕ→ℕ) (hρ : ∀q∈Q,0<ρ q ∧ ρ q<q)
    (avoid : ∀p∈W,p.Prime ∧ p.log2=j ∧ ∀q∈Q,p%q≠ρ q) :
    (W.card:ℝ)*(∏q∈smallPrimes j,(1+odds Q ρ q)) ≤ (2*(2+2^64):ℝ)*2^j := by
  let b := sieveIndex j
  let Z := 2^(16*b)
  let P := smallPrimes j
  let G := normalizer P Z (odds Q ρ)
  have bp : 0<b := Nat.succ_pos _
  have above {p q : ℕ} (hp : p∈W) (hq : q∈P) : q<p := by
    have qd := smallData hq
    have ⟨pr,logeq,_⟩ := avoid p hp
    have lb := Nat.log2_self_le pr.ne_zero
    rw [logeq] at lb
    have qmax := qd.2.2
    change q≤2^(j/128+1) at qmax
    by_cases low : j<2
    · interval_cases j <;> norm_num at qmax <;> have := qd.2.1 <;> omega
    · exact qmax.trans_lt ((Nat.pow_lt_pow_right (by decide : 1<2) (by omega : j/128+1<j)).trans_le lb)
  have allowed (p : ℕ) (hp : p∈W) (q : ℕ) (hq : q∈P) : score Q ρ q (p%q)=odds Q ρ q := by
    have pr := (avoid p hp).1
    have qp := (smallData hq).1
    have lt := above hp hq
    have nd : p%q≠0 := fun eq=>Nat.ne_of_lt lt
      ((Nat.prime_dvd_prime_iff_eq qp pr).mp (Nat.dvd_of_mod_eq_zero eq))
    unfold score
    apply if_neg
    by_cases mem : q∈Q
    · simp only [badResidues,if_pos mem,mem_insert,mem_singleton]
      rintro (z|z)
      · exact nd z
      · exact (avoid p hp).2.2 q mem z
    · simpa [badResidues,mem] using nd
  have inside : W⊆range (2^(j+1)) := by
    intro p hp
    exact mem_range.mpr ((avoid p hp).2.1 ▸ (Nat.lt_log2_self : p<2^(p.log2+1)))
  have fs := finiteSieve (Z:=Z) (P:=P) (fun q hq=>(smallData hq).1)
    (fun q hq=>(oddsData Q ρ (smallData hq).2.1 (hρ q)).1)
    (fun q hq=>(localMoments Q ρ (smallData hq).2.1 (hρ q)).1)
    (fun q hq=>(localMoments Q ρ (smallData hq).2.1 (hρ q)).2.1)
    (fun q hq=>(localMoments Q ρ (smallData hq).2.1 (hρ q)).2.2) inside allowed
  have empty : ∅∈trunc P Z := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by
    simpa only [modulus,prod_empty] using (Nat.one_le_two_pow (n:=16*b))⟩
  have one : 1≤G := by
    have v := single_le_sum (s:=trunc P Z) (f:=fun S=>∏q∈S,odds Q ρ q) (fun S hs=>prod_nonneg
      (fun q hq=>(oddsData Q ρ (smallData (mem_powerset.mp (mem_filter.mp hs).1 hq)).2.1
        (hρ q)).1)) empty
    change 1≤∑S∈trunc P Z,∏q∈S,odds Q ρ q
    simpa only [prod_empty] using v
  have zerr : Z^4≤(2:ℕ)^64*2^j := by
    change ((2:ℕ)^(16*(j/128+1)))^4≤2^64*2^j
    rw [←pow_mul,←pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have err : (Z:ℝ)^4 ≤ 2^64*(2:ℝ)^j := by exact_mod_cast zerr
  change (W.card:ℝ)*G^2 ≤ ((2^(j+1):ℕ):ℝ)*G+(Z:ℝ)^4 at fs
  push_cast at fs
  rw [pow_succ (2:ℝ) j] at fs
  have wg : (W.card:ℝ)*G ≤ (2+2^64)*(2:ℝ)^j := by
    apply le_of_mul_le_mul_right (a:=G) _ (by linarith only [one])
    have non : (0:ℝ)≤2^64*(2:ℝ)^j := by positivity
    nlinarith only [fs,err,mul_le_mul_of_nonneg_left one non]
  have norm := sieveDenominator P Q ρ bp (fun q hq=>smallData hq) hρ
  change _ ≤ 2*G at norm
  nlinarith only [wg,mul_le_mul_of_nonneg_left norm (Nat.cast_nonneg W.card)]

theorem localCompare (j : ℕ) (Q : Finset ℕ) (ρ : ℕ→ℕ) (hρ : ∀q∈Q,0<ρ q ∧ ρ q<q) :
    let P := smallPrimes j
    1 ≤ (∏q∈P,(1+odds Q ρ q))*density P*density (Q∩P) := by
  classical
  let P := smallPrimes j
  have point (q : ℕ) (hq : q∈P) :
      1≤(1+odds Q ρ q)*freePart q*(if q∈Q then freePart q else 1) := by
    have hp := (smallData hq).2.1
    have qr : (5:ℝ)≤q := by exact_mod_cast hp
    have qp : 0<(q:ℝ) := by linarith
    by_cases mem : q∈Q
    · obtain ⟨pos,_⟩ := hρ q mem
      have ne : 0≠ρ q := by omega
      simp [mem,odds,badResidues,ne,freePart]
      have := (show 0<(q:ℝ)-2 by linarith)
      field_simp
      nlinarith
    · simp [mem,odds,badResidues,freePart]
      have := (show 0<(q:ℝ)-1 by linarith)
      field_simp
      nlinarith
  have eq : P.filter (fun q=>q∈Q)=Q∩P := by ext; simp [and_comm]
  have le := prod_le_prod (fun _ _=>zero_le_one) point
  simpa only [prod_const_one,prod_mul_distrib,←prod_filter,eq,density] using le

/-- **The class sieve.** The primes `p` of the dyadic block `j` with `p % q ≠ ρ q` for each
`q ∈ Q` number at most `C 2^j / (j + 1)` times the product of `1 - 1 / q` over `Q`. -/
theorem sieveUpperClass (j : ℕ) (Q W : Finset ℕ) (ρ : ℕ→ℕ)
    (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q^4≤2^j) (hρ : ∀q∈Q,0<ρ q ∧ ρ q<q)
    (avoid : ∀p∈W,p.Prime ∧ p.log2=j ∧ ∀q∈Q,p%q≠ρ q) :
    (W.card:ℝ) ≤ upperConstant*2^j/((j:ℝ)+1)*∏q∈Q,(1-(q:ℝ)⁻¹) := by
  classical
  let b := sieveIndex j
  let z := 2^b
  let P := smallPrimes j
  let I := Q∩P
  let T := Q\P
  let B := ∏q∈P,(1+odds Q ρ q)
  let D : ℝ := 2*(2+2^64)
  let X : ℝ := 2^j
  have ws := survivors j Q W ρ hρ avoid
  change (W.card:ℝ)*B≤D*X at ws
  have loc := localCompare j Q ρ hρ
  change 1≤B*density P*density I at loc
  have cor := tailCorrection Q pr
  change 1≤Real.exp 258*density T at cor
  have full : density I*density T=density Q := Finset.prod_inter_mul_prod_sdiff Q P freePart
  have ip : 0<density I := densityPos I (fun q hq=>(pr q (mem_inter.mp hq).1).1)
  have pp : 0<density P := densityPos P (fun _ hq=>(smallData hq).1)
  have zprod := windowProduct z ({3}:Finset ℕ) (H:=1) (by norm_num)
  change density P*Real.log ((z:ℝ)+1) ≤ Real.exp (2+1) at zprod
  norm_num only [show (2:ℝ)+1=3 by norm_num] at zprod
  have zp : 0<z := pow_pos (by decide) _
  have logpos := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) z; linarith : 1≤(z:ℝ)+1)
  have DX : 0≤D*X := by dsimp [D,X]; positivity
  have wl : (W.card:ℝ)*Real.log ((z:ℝ)+1) ≤ D*X*Real.exp 3*density I := calc
    _ ≤ ((W.card:ℝ)*(B*density P*density I))*Real.log ((z:ℝ)+1) :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _) loc) logpos
    _ = ((W.card:ℝ)*B)*(density P*Real.log ((z:ℝ)+1))*density I := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul ws zprod (mul_nonneg pp.le logpos) DX) ip.le
  have factor : density I ≤ Real.exp 258*density Q := calc
    _ ≤ density I*(Real.exp 258*density T) := le_mul_of_one_le_right ip.le cor
    _ = _ := by rw [←full]; ring
  have jj : j+1≤128*b := by dsimp [b,sieveIndex]; omega
  have jjr : (j:ℝ)+1≤128*(b:ℝ) := by exact_mod_cast jj
  have lg := Real.log_le_log (by exact_mod_cast zp : 0<(z:ℝ)) (by linarith : (z:ℝ)≤(z:ℝ)+1)
  have logz : Real.log (z:ℝ)=(b:ℝ)*Real.log 2 := by
    change Real.log (((2:ℕ)^b:ℕ):ℝ)=_
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  rw [logz] at lg
  have half : (1:ℝ)/2≤Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have time : (j:ℝ)+1≤256*Real.log ((z:ℝ)+1) := by
    linarith only [jjr,lg,mul_le_mul_of_nonneg_left half (Nat.cast_nonneg (α:=ℝ) b)]
  change (W.card:ℝ)≤upperConstant*X/((j:ℝ)+1)*density Q
  rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  calc
    _ ≤ (W.card:ℝ)*(256*Real.log ((z:ℝ)+1)) := mul_le_mul_of_nonneg_left time (Nat.cast_nonneg _)
    _ = 256*((W.card:ℝ)*Real.log ((z:ℝ)+1)) := by ring
    _ ≤ 256*(D*X*Real.exp 3*density I) := by linarith only [wl]
    _ ≤ 256*(D*X*Real.exp 3*(Real.exp 258*density Q)) := by
      gcongr
    _ = _ := by dsimp only [upperConstant,D]; ring

#print axioms sieveUpperClass
end Erdos1052.ClassSieve
