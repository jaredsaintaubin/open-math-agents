import Mathlib
import OMAReductions.R_Erdos1052_erdos_1052_R2
import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3

/-! Scale-relative sieve bridge for the reciprocal tail of the simple primes
of a unitary perfect number (Erdős problem 1052).

A prime `q` is cheap at the dyadic scale `j` if `q^4 ≤ 2^j` and
`q * v_q(n) * (j+1)^3 ≤ 2^j`. A scale is saturated if the cheap primes have
small harmonic mass: the product of `1 - 1/q` over them exceeds
`1/log(j+2)^2`. The hit form replaces `v_q(n)` by `blockHits n j q`, the
number of simple primes `p` of block `j` with `q ∣ p+1`. The capacity
identity gives `blockHits n j q ≤ v_q(n)`.

`hitUnsaturatedTail` and `unsaturatedTail` give a uniform reciprocal tail on
the unsaturated scales. `H2_of_sieve_hit` and `H2_of_sieve` reduce hypothesis
H2 of reduction `Erdos1052.erdos_1052.R2.H1.R3.H2.R1.H1.R3` to the saturated
scales. `windowTail` gives the tail for every family with a window of cheap
primes at each large scale.

The analytic input `SieveUpper` is a hypothesis in this file. It is the
standard upper-bound sieve of dimension two (Brun or Selberg). This file does
not prove it. -/

namespace FableSieveTail1052
open OMA.R_Erdos1052_erdos_1052_R2 (sum_udiv_eq_prod sum_udiv_of_isUnitaryPerfect)

/-- The odd primes that divide `n` exactly once. -/
def simples (n : ℕ) : Finset ℕ := n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)

/-- The exact incoming valuation of an odd prime. -/
theorem oddCapacity {n q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (qp : q.Prime) (q2 : q≠2) :
    (∑p∈n.primeFactors,(p^n.factorization p+1).factorization q)=n.factorization q := by
  let a (p : ℕ):=p^n.factorization p+1
  obtain ⟨nz,prod⟩:=sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod nz.ne'] at prod
  have eq : (∏p∈n.primeFactors,a p)=2*n := by simpa only [a,Nat.add_comm 1] using prod
  have notdvd : ¬q∣2 := fun h=>q2 ((Nat.prime_dvd_prime_iff_eq qp Nat.prime_two).mp h)
  change (∑p∈n.primeFactors,(a p).factorization q)=_
  rw [←Nat.factorization_prod_apply (fun p (_ : p∈n.primeFactors)=>by dsimp [a]; omega),eq,
    Nat.factorization_mul (by decide) nz.ne',Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd notdvd,zero_add]

theorem multiplicityExceptions {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (P Q : Finset ℕ)
    (ps : P⊆n.primeFactors) (qs : ∀q∈Q,q.Prime ∧ q≠2) :
    (P.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1)).card ≤ ∑q∈Q,n.factorization q := by
  classical
  let F (q : ℕ):=P.filter (fun p=>q∣p^n.factorization p+1)
  have count (q : ℕ) (hq : q∈Q) : (F q).card≤n.factorization q := by
    have pos (p : ℕ) (hp : p∈F q) : 1≤(p^n.factorization p+1).factorization q :=
      (qs q hq).1.factorization_pos_of_dvd (by omega) (Finset.mem_filter.mp hp).2
    have s:=Finset.sum_le_sum pos
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at s
    rw [←oddCapacity hn (qs q hq).1 (qs q hq).2]
    exact s.trans (Finset.sum_le_sum_of_subset_of_nonneg ((Finset.filter_subset _ _).trans ps) (fun _ _ _=>Nat.zero_le _))
  have sub : P.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1) ⊆ Q.biUnion F := by
    intro p hp
    obtain ⟨pp,q,hq,d⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨pp,d⟩⟩
  exact ((Finset.card_le_card sub).trans Finset.card_biUnion_le).trans (Finset.sum_le_sum count)

/-- Sift a set of simple primes by any set of odd primes. The cost is the total valuation. -/
theorem siftSimple {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (W Q : Finset ℕ)
    (ws : W⊆simples n) (qs : ∀q∈Q,q.Prime ∧ q≠2) :
    W.card ≤ (∑q∈Q,n.factorization q) + (W.filter (fun p=>∀q∈Q,¬q∣p+1)).card := by
  classical
  let R:=W.filter (fun p=>∃q∈Q,q∣p^n.factorization p+1)
  have bound:=multiplicityExceptions hn W Q (ws.trans (Finset.filter_subset _ _)) qs
  let V:=W.filter (fun p=>∀q∈Q,¬q∣p+1)
  have inc : W\R⊆V := by
    intro p hp
    obtain ⟨pp,nr⟩:=Finset.mem_sdiff.mp hp
    have one:=(Finset.mem_filter.mp (ws pp)).2.2
    refine Finset.mem_filter.mpr ⟨pp,?_⟩
    intro q hq dv
    exact nr (Finset.mem_filter.mpr ⟨pp,q,hq,by simpa [one] using dv⟩)
  have c:=Finset.card_sdiff_add_card_eq_card (show R⊆W from Finset.filter_subset _ _)
  have cc:=Finset.card_le_card inc
  change R.card≤_ at bound
  change W.card≤_+V.card
  omega

theorem sumBeyond {f : ℕ→ℝ} (sm : Summable f) (non : ∀j,0≤f j) {ε : ℝ} (ep : 0<ε) :
    ∃J : ℕ,∀S : Finset ℕ,(∀j∈S,J≤j) → (∑j∈S,f j)≤ε := by
  have ev:=(tendsto_order.mp sm.tendsto_sum_tsum_nat).1 ((∑'j : ℕ,f j)-ε) (by linarith)
  obtain ⟨J,big⟩:=Filter.eventually_atTop.mp ev
  refine ⟨J,?_⟩
  intro S high
  have dis : Disjoint (Finset.range J) S := Finset.disjoint_left.mpr (fun j hr hs=> (not_lt_of_ge (high j hs)) (Finset.mem_range.mp hr))
  have u:=sm.sum_le_tsum ((Finset.range J)∪S) (fun j _=>non j)
  rw [Finset.sum_union dis] at u
  linarith only [u,big J le_rfl]

/-- A summable bound for the dyadic counts gives a uniform reciprocal tail. -/
theorem dyadicUniformTail {f : ℕ→ℝ} (sm : Summable f) (non : ∀j,0≤f j) {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀W : Finset ℕ,(∀p∈W,A<p) →
    (∀j : ℕ,((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ)≤(2:ℝ)^j*f j) →
    (∑p∈W,((p:ℝ)+1)⁻¹)≤ε := by
  classical
  obtain ⟨J,bound⟩:=sumBeyond sm non ep
  refine ⟨2^J,?_⟩
  intro W large count
  let S:=W.image Nat.log2
  have hi (j : ℕ) (hj:j∈S) : J≤j := by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    have b:=large p hp
    exact (Nat.le_log2 (Nat.ne_of_gt ((Nat.zero_le _).trans_lt b))).mpr b.le
  have part (j : ℕ) (_ : j∈S) : (∑p∈W.filter (fun p : ℕ=>p.log2=j),((p:ℝ)+1)⁻¹)≤f j := by
    have pw : (0:ℝ)<2^j := by positivity
    have point (p : ℕ) (hp : p∈W.filter (fun p : ℕ=>p.log2=j)) : ((p:ℝ)+1)⁻¹ ≤ ((2:ℝ)^j)⁻¹ := by
      obtain ⟨pm,hj⟩:=Finset.mem_filter.mp hp
      have nz:=large p pm
      have v:=Nat.log2_self_le (Nat.ne_of_gt ((Nat.zero_le _).trans_lt nz))
      rw [hj] at v
      apply inv_anti₀ pw
      have vv : (2:ℝ)^j≤p := by exact_mod_cast v
      linarith only [vv]
    have s:=Finset.sum_le_sum point
    rw [Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv] at s
    exact s.trans ((div_le_iff₀ pw).mpr (by simpa [mul_comm] using count j))
  have eq:=Finset.sum_fiberwise_of_maps_to (g:=Nat.log2) (s:=W) (t:=S) (fun j hj=>Finset.mem_image.mpr ⟨j,hj,rfl⟩) (fun p : ℕ=>((p:ℝ)+1)⁻¹)
  rw [←eq]
  exact (Finset.sum_le_sum part).trans (bound S hi)

/-- The Bertrand weight `1/((j+2) log(j+2)^2)`. -/
noncomputable def bertrand (j : ℕ) : ℝ := (((j:ℝ)+2)*(Real.log ((j:ℝ)+2))^2)⁻¹

theorem bertrand_nonneg (j : ℕ) : 0 ≤ bertrand j := by
  unfold bertrand
  positivity

/-- The Bertrand weight telescopes against `1/log`. -/
theorem bertrand_step (j : ℕ) :
    bertrand (j+1) ≤ (Real.log ((j:ℝ)+2))⁻¹-(Real.log ((j:ℝ)+3))⁻¹ := by
  have jn : (0:ℝ)≤j := Nat.cast_nonneg j
  have ha : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith)
  have hb : 0<Real.log ((j:ℝ)+3) := Real.log_pos (by linarith)
  have hab : Real.log ((j:ℝ)+2) ≤ Real.log ((j:ℝ)+3) := Real.log_le_log (by linarith) (by linarith)
  have gap : 1 ≤ (Real.log ((j:ℝ)+3)-Real.log ((j:ℝ)+2))*((j:ℝ)+3) := by
    have h:=Real.log_le_sub_one_of_pos (show (0:ℝ)<((j:ℝ)+2)/((j:ℝ)+3) by positivity)
    rw [Real.log_div (by linarith) (by linarith)] at h
    have e : ((j:ℝ)+2)/((j:ℝ)+3)-1 = -(((j:ℝ)+3)⁻¹) := by
      field_simp
      ring
    rw [e] at h
    have m:=mul_le_mul_of_nonneg_right h (show (0:ℝ)≤(j:ℝ)+3 by linarith)
    have c : -(((j:ℝ)+3)⁻¹)*((j:ℝ)+3) = -1 := by
      field_simp
    rw [c] at m
    linarith only [m]
  have cast : (((j+1:ℕ):ℝ)+2)=(j:ℝ)+3 := by push_cast; ring
  unfold bertrand
  rw [cast,inv_sub_inv ha.ne' hb.ne',inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
  set a:=Real.log ((j:ℝ)+2)
  set b:=Real.log ((j:ℝ)+3)
  have sq : a*b ≤ b^2 := by nlinarith only [hab,hb]
  have bb : 0≤b^2 := by positivity
  calc
    1*(a*b) ≤ 1*b^2 := by linarith only [sq]
    _ ≤ ((b-a)*((j:ℝ)+3))*b^2 := mul_le_mul_of_nonneg_right gap bb
    _ = (b-a)*(((j:ℝ)+3)*b^2) := by ring

theorem bertrand_partial (N : ℕ) :
    (∑j∈Finset.range (N+1),bertrand j) ≤ bertrand 0+(Real.log 2)⁻¹-(Real.log ((N:ℝ)+2))⁻¹ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have step:=bertrand_step N
    have cast : (((N+1:ℕ):ℝ)+2)=(N:ℝ)+3 := by push_cast; ring
    rw [cast]
    linarith only [ih,step]

theorem bertrand_summable : Summable bertrand := by
  apply summable_of_sum_range_le (c:=bertrand 0+(Real.log 2)⁻¹) bertrand_nonneg
  intro N
  cases N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty]
    have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
    have := bertrand_nonneg 0
    positivity
  | succ N =>
    have pos : 0≤(Real.log ((N:ℝ)+2))⁻¹ :=
      inv_nonneg.mpr (Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) N]))
    linarith only [bertrand_partial N,pos]

/-- The reciprocal sum of a set is at most the sum of the dyadic count bounds. -/
theorem dyadicSum {f : ℕ→ℝ} (W : Finset ℕ) (pos : ∀p∈W,0<p)
    (count : ∀j : ℕ,((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ)≤(2:ℝ)^j*f j) :
    (∑p∈W,((p:ℝ)+1)⁻¹) ≤ ∑j∈W.image Nat.log2,f j := by
  classical
  let S:=W.image Nat.log2
  have part (j : ℕ) (_ : j∈S) : (∑p∈W.filter (fun p : ℕ=>p.log2=j),((p:ℝ)+1)⁻¹)≤f j := by
    have pw : (0:ℝ)<2^j := by positivity
    have point (p : ℕ) (hp : p∈W.filter (fun p : ℕ=>p.log2=j)) : ((p:ℝ)+1)⁻¹ ≤ ((2:ℝ)^j)⁻¹ := by
      obtain ⟨pm,hj⟩:=Finset.mem_filter.mp hp
      have v:=Nat.log2_self_le (pos p pm).ne'
      rw [hj] at v
      apply inv_anti₀ pw
      have vv : (2:ℝ)^j≤p := by exact_mod_cast v
      linarith only [vv]
    have s:=Finset.sum_le_sum point
    rw [Finset.sum_const,nsmul_eq_mul,←div_eq_mul_inv] at s
    exact s.trans ((div_le_iff₀ pw).mpr (by simpa [mul_comm] using count j))
  have eq:=Finset.sum_fiberwise_of_maps_to (g:=Nat.log2) (s:=W) (t:=S) (fun j hj=>Finset.mem_image.mpr ⟨j,hj,rfl⟩) (fun p : ℕ=>((p:ℝ)+1)⁻¹)
  rw [←eq]
  exact Finset.sum_le_sum part

/-- A telescoping bound for a sum over any finite set of indices at least `J`. -/
theorem telescopeBound {f g : ℕ→ℝ} {J : ℕ} (fn : ∀j,0≤f j) (gn : ∀j,0≤g j)
    (step : ∀j,J≤j → f j ≤ g j-g (j+1)) (S : Finset ℕ) (hS : ∀j∈S,J≤j) :
    (∑j∈S,f j) ≤ g J := by
  classical
  by_cases empty : S=∅
  · rw [empty,Finset.sum_empty]
    exact gn J
  obtain ⟨i,hi⟩:=Finset.nonempty_iff_ne_empty.mpr empty
  let M:=S.sup id+1
  have jm : J≤M := by
    have top : i≤S.sup id := Finset.le_sup (f:=id) hi
    have low:=hS i hi
    dsimp [M]
    omega
  have sub : S⊆Finset.Ico J M := by
    intro j hj
    have top : j≤S.sup id := Finset.le_sup (f:=id) hj
    exact Finset.mem_Ico.mpr ⟨hS j hj,by dsimp [M]; omega⟩
  have mono:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun j _ _=>fn j)
  have bound : (∑j∈Finset.Ico J M,f j) ≤ ∑j∈Finset.Ico J M,(g j-g (j+1)) :=
    Finset.sum_le_sum (fun j hj=>step j (Finset.mem_Ico.mp hj).1)
  have tele : (∑j∈Finset.Ico J M,(g j-g (j+1))) = g J-g M := by
    rw [Finset.sum_Ico_eq_sum_range]
    have h:=Finset.sum_range_sub' (fun k=>g (J+k)) (M-J)
    simp only [Nat.add_zero,Nat.add_sub_of_le jm] at h
    exact h
  linarith only [mono,bound,tele,gn M]

/-- The analytic input. It is the upper-bound sieve of dimension two for
primes `p` in a dyadic block with `p+1` free of the odd primes of `Q`. -/
def SieveUpper (C : ℝ) : Prop :=
  ∀ (j : ℕ) (Q W : Finset ℕ),(∀q∈Q,q.Prime ∧ q≠2 ∧ q^4≤2^j) →
    (∀p∈W,p.Prime ∧ p.log2=j ∧ ∀q∈Q,¬q∣p+1) →
    (W.card:ℝ) ≤ C*2^j/((j:ℝ)+1)*∏q∈Q,(1-(q:ℝ)⁻¹)

/-- The number of simple primes of `n` in block `j` whose successor is divisible by `q`. -/
def blockHits (n j q : ℕ) : ℕ := ((simples n).filter (fun p=>p.log2=j ∧ q∣p+1)).card

/-- The primes that few simple primes of block `j` meet. -/
def cheapHit (n j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2^j)).filter (fun q=>q.Prime ∧ q≠2 ∧ q^4≤2^j ∧ q*blockHits n j q*(j+1)^3≤2^j)

noncomputable def hitProduct (n j : ℕ) : ℝ := ∏q∈cheapHit n j,(1-(q:ℝ)⁻¹)

/-- The primes of `cheapHit` have small harmonic mass. -/
def HitSaturated (n j : ℕ) : Prop := 1 < hitProduct n j*(Real.log ((j:ℝ)+2))^2

/-- The primes that are cheap at the dyadic scale `j` by their valuation in `n`. -/
def cheap (n j : ℕ) : Finset ℕ :=
  (Finset.Icc 1 (2^j)).filter (fun q=>q.Prime ∧ q≠2 ∧ q^4≤2^j ∧ q*n.factorization q*(j+1)^3≤2^j)

noncomputable def cheapProduct (n j : ℕ) : ℝ := ∏q∈cheap n j,(1-(q:ℝ)⁻¹)

/-- The cheap primes at scale `j` have small harmonic mass. -/
def Saturated (n j : ℕ) : Prop := 1 < cheapProduct n j*(Real.log ((j:ℝ)+2))^2

/-- A cost of at most `2^j/(q (j+1)^3)` for each prime sums to at most `2^j/(j+1)^2`. -/
theorem costBound (j : ℕ) (Q : Finset ℕ) (k : ℕ→ℕ) (sub : Q⊆Finset.Icc 1 (2^j))
    (cost : ∀q∈Q,q*k q*(j+1)^3≤2^j) :
    (∑q∈Q,(k q:ℝ)) ≤ (2:ℝ)^j/((j:ℝ)+1)^2 := by
  have jp : (0:ℝ)<(j:ℝ)+1 := by positivity
  have point (q : ℕ) (hq : q∈Q) : (k q:ℝ) ≤ (2:ℝ)^j/((j:ℝ)+1)^3*(q:ℝ)⁻¹ := by
    have q1 : 1≤q := (Finset.mem_Icc.mp (sub hq)).1
    have qp : (0:ℝ)<q := by exact_mod_cast q1
    have c : ((q*k q*(j+1)^3:ℕ):ℝ) ≤ ((2^j:ℕ):ℝ) := by exact_mod_cast cost q hq
    push_cast at c
    rw [←div_eq_mul_inv,div_div,le_div_iff₀ (by positivity)]
    linarith only [c]
  have harm : (∑q∈Q,(q:ℝ)⁻¹) ≤ (j:ℝ)+1 := by
    have mono:=Finset.sum_le_sum_of_subset_of_nonneg sub
      (f:=fun q : ℕ=>(q:ℝ)⁻¹) (fun q _ _=>inv_nonneg.mpr (Nat.cast_nonneg q))
    have hb:=harmonic_le_one_add_log (2^j)
    rw [harmonic_eq_sum_Icc] at hb
    push_cast at hb
    rw [Real.log_pow] at hb
    have l2 : Real.log 2 ≤ 1 := by linarith only [Real.log_two_lt_d9]
    have jl : (j:ℝ)*Real.log 2 ≤ (j:ℝ) := by
      nlinarith only [l2,Nat.cast_nonneg (α:=ℝ) j]
    linarith only [mono,hb,jl]
  calc
    (∑q∈Q,(k q:ℝ)) ≤ ∑q∈Q,(2:ℝ)^j/((j:ℝ)+1)^3*(q:ℝ)⁻¹ := Finset.sum_le_sum point
    _ = (2:ℝ)^j/((j:ℝ)+1)^3*(∑q∈Q,(q:ℝ)⁻¹) := by rw [Finset.mul_sum]
    _ ≤ (2:ℝ)^j/((j:ℝ)+1)^3*((j:ℝ)+1) := mul_le_mul_of_nonneg_left harm (by positivity)
    _ = (2:ℝ)^j/((j:ℝ)+1)^2 := by
      field_simp

/-- The count of simple primes in one dyadic block. It holds for every natural
number `n` and every scale. The proof is a union bound and the sieve. -/
theorem hitBlockCount {C : ℝ} (sieve : SieveUpper C) (n j : ℕ) (W : Finset ℕ)
    (ws : W⊆simples n) (hj : ∀p∈W,p.log2=j) :
    (W.card:ℝ) ≤ (2:ℝ)^j/((j:ℝ)+1)^2+C*2^j/((j:ℝ)+1)*hitProduct n j := by
  classical
  let Q:=cheapHit n j
  have data (q : ℕ) (hq : q∈Q) : q.Prime ∧ q≠2 ∧ q^4≤2^j := by
    obtain ⟨_,prime,odd,size,_⟩:=Finset.mem_filter.mp hq
    exact ⟨prime,odd,size⟩
  let F (q : ℕ):=W.filter (fun p=>q∣p+1)
  let V:=W.filter (fun p=>∀q∈Q,¬q∣p+1)
  have cover : W⊆Q.biUnion F∪V := by
    intro p hp
    by_cases h : ∀q∈Q,¬q∣p+1
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp,h⟩)
    · push Not at h
      obtain ⟨q,hq,d⟩:=h
      exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨q,hq,Finset.mem_filter.mpr ⟨hp,d⟩⟩)
  have hit (q : ℕ) (_ : q∈Q) : (F q).card ≤ blockHits n j q := by
    apply Finset.card_le_card
    intro p hp
    obtain ⟨pw,d⟩:=Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨ws pw,hj p pw,d⟩
  have nat : W.card ≤ (∑q∈Q,blockHits n j q)+V.card :=
    ((Finset.card_le_card cover).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum hit)) _)
  have survivors:=sieve j Q V data (by
    intro p hp
    obtain ⟨pw,avoid⟩:=Finset.mem_filter.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp (ws pw)).1,hj p pw,avoid⟩)
  have real : (W.card:ℝ) ≤ ((∑q∈Q,blockHits n j q:ℕ):ℝ)+(V.card:ℝ) := by
    exact_mod_cast nat
  push_cast at real
  have cost:=costBound j Q (blockHits n j) (Finset.filter_subset _ _)
    (fun q hq=>(Finset.mem_filter.mp hq).2.2.2.2)
  change (V.card:ℝ) ≤ C*2^j/((j:ℝ)+1)*hitProduct n j at survivors
  linarith only [real,cost,survivors]

/-- The summable majorant for the unsaturated scales. -/
noncomputable def majorant (C : ℝ) (j : ℕ) : ℝ := (((j:ℝ)+1)^2)⁻¹+2*C*bertrand j

theorem majorant_nonneg {C : ℝ} (cp : 0≤C) (j : ℕ) : 0 ≤ majorant C j := by
  unfold majorant
  have:=bertrand_nonneg j
  positivity

theorem majorant_summable (C : ℝ) : Summable (majorant C) := by
  have sq : Summable (fun j : ℕ=>(((j:ℝ)+1)^2)⁻¹) := by
    have base : Summable (fun j : ℕ=>((j:ℝ)^2)⁻¹) := Real.summable_nat_pow_inv.mpr one_lt_two
    have shift:=(summable_nat_add_iff 1).mpr base
    simpa using shift
  exact sq.add (bertrand_summable.mul_left (2*C))

theorem hitUnsaturatedBlock {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) (n j : ℕ)
    (W : Finset ℕ) (ws : W⊆simples n) (hj : ∀p∈W,p.log2=j) (unsat : ¬HitSaturated n j) :
    (W.card:ℝ) ≤ (2:ℝ)^j*majorant C j := by
  have count:=hitBlockCount sieve n j W ws hj
  have jn : (0:ℝ)≤j := Nat.cast_nonneg j
  have lp : 0<Real.log ((j:ℝ)+2) := Real.log_pos (by linarith)
  have small : hitProduct n j*(Real.log ((j:ℝ)+2))^2 ≤ 1 := not_lt.mp unsat
  have prod : hitProduct n j ≤ ((Real.log ((j:ℝ)+2))^2)⁻¹ := by
    rw [←one_div,le_div_iff₀ (by positivity)]
    exact small
  have pw : (0:ℝ)<2^j := by positivity
  have coef : 0 ≤ C*2^j/((j:ℝ)+1) := by positivity
  have step:=mul_le_mul_of_nonneg_left prod coef
  have compare : C*2^j/((j:ℝ)+1)*((Real.log ((j:ℝ)+2))^2)⁻¹ ≤ (2:ℝ)^j*(2*C*bertrand j) := by
    unfold bertrand
    have den : ((j:ℝ)+1)⁻¹ ≤ 2*((j:ℝ)+2)⁻¹ := by
      rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [jn]
    have li : 0≤((Real.log ((j:ℝ)+2))^2)⁻¹ := by positivity
    have scale : 0≤C*2^j*((Real.log ((j:ℝ)+2))^2)⁻¹ := by positivity
    have m:=mul_le_mul_of_nonneg_left den scale
    rw [mul_inv]
    calc
      C*2^j/((j:ℝ)+1)*((Real.log ((j:ℝ)+2))^2)⁻¹
          = C*2^j*((Real.log ((j:ℝ)+2))^2)⁻¹*((j:ℝ)+1)⁻¹ := by ring
      _ ≤ C*2^j*((Real.log ((j:ℝ)+2))^2)⁻¹*(2*((j:ℝ)+2)⁻¹) := m
      _ = (2:ℝ)^j*(2*C*(((j:ℝ)+2)⁻¹*((Real.log ((j:ℝ)+2))^2)⁻¹)) := by ring
  unfold majorant
  have expand : (2:ℝ)^j*((((j:ℝ)+1)^2)⁻¹+2*C*bertrand j)
      = (2:ℝ)^j/((j:ℝ)+1)^2+(2:ℝ)^j*(2*C*bertrand j) := by ring
  rw [expand]
  linarith only [count,step,compare]

/-- The simple primes in scales that are not hit-saturated have a uniform
reciprocal tail. The statement holds for every natural number `n`. -/
theorem hitUnsaturatedTail {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀n : ℕ,∀W : Finset ℕ,W⊆simples n →
    (∀p∈W,A<p ∧ ¬HitSaturated n p.log2) → (∑p∈W,((p:ℝ)+1)⁻¹)≤ε := by
  classical
  obtain ⟨A,tail⟩:=dyadicUniformTail (majorant_summable C) (majorant_nonneg cp) ep
  refine ⟨A,?_⟩
  intro n W ws props
  apply tail W (fun p hp=>(props p hp).1)
  intro j
  let B:=W.filter (fun p : ℕ=>p.log2=j)
  change (B.card:ℝ) ≤ _
  by_cases empty : B=∅
  · rw [empty]
    simpa using mul_nonneg (show (0:ℝ)≤2^j by positivity) (majorant_nonneg cp j)
  · obtain ⟨p,hp⟩:=Finset.nonempty_iff_ne_empty.mpr empty
    obtain ⟨pw,pj⟩:=Finset.mem_filter.mp hp
    have unsat : ¬HitSaturated n j := pj ▸ (props p pw).2
    exact hitUnsaturatedBlock cp sieve n j B ((Finset.filter_subset _ _).trans ws)
      (fun r hr=>(Finset.mem_filter.mp hr).2) unsat

/-- The explicit form of the tail. The simple primes `p ≥ 2^J` in scales that
are not hit-saturated have reciprocal sum at most `1/J + 2C/log(J+1)`. -/
theorem hitExplicitTail {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) {J : ℕ} (hJ : 1≤J) (n : ℕ)
    (W : Finset ℕ) (ws : W⊆simples n) (props : ∀p∈W,2^J≤p ∧ ¬HitSaturated n p.log2) :
    (∑p∈W,((p:ℝ)+1)⁻¹) ≤ (J:ℝ)⁻¹+2*C*(Real.log ((J:ℝ)+1))⁻¹ := by
  classical
  have pos (p : ℕ) (hp : p∈W) : 0<p := lt_of_lt_of_le (by positivity) (props p hp).1
  have count (j : ℕ) : ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ) ≤ (2:ℝ)^j*majorant C j := by
    let B:=W.filter (fun p : ℕ=>p.log2=j)
    change (B.card:ℝ) ≤ _
    by_cases empty : B=∅
    · rw [empty]
      simpa using mul_nonneg (show (0:ℝ)≤2^j by positivity) (majorant_nonneg cp j)
    · obtain ⟨p,hp⟩:=Finset.nonempty_iff_ne_empty.mpr empty
      obtain ⟨pw,pj⟩:=Finset.mem_filter.mp hp
      have unsat : ¬HitSaturated n j := pj ▸ (props p pw).2
      exact hitUnsaturatedBlock cp sieve n j B ((Finset.filter_subset _ _).trans ws)
        (fun r hr=>(Finset.mem_filter.mp hr).2) unsat
  have first:=dyadicSum W pos count
  let S:=W.image Nat.log2
  have high (j : ℕ) (hj : j∈S) : J≤j := by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    exact (Nat.le_log2 (pos p hp).ne').mpr (props p hp).1
  have sq : (∑j∈S,(((j:ℝ)+1)^2)⁻¹) ≤ (J:ℝ)⁻¹ := by
    refine telescopeBound (f:=fun j : ℕ=>(((j:ℝ)+1)^2)⁻¹) (g:=fun j : ℕ=>(j:ℝ)⁻¹)
      (fun j=>by positivity) (fun j=>by positivity) ?_ S high
    intro j hj
    have j1 : (1:ℝ)≤j := by exact_mod_cast hJ.trans hj
    show (((j:ℝ)+1)^2)⁻¹ ≤ (j:ℝ)⁻¹-(((j+1:ℕ):ℝ))⁻¹
    push_cast
    rw [inv_sub_inv (by linarith only [j1]) (by linarith only [j1]),inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [j1]
  have bt : (∑j∈S,bertrand j) ≤ (Real.log ((J:ℝ)+1))⁻¹ := by
    refine telescopeBound (f:=bertrand) (g:=fun j : ℕ=>(Real.log ((j:ℝ)+1))⁻¹) bertrand_nonneg
      (fun j=>inv_nonneg.mpr (Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) j]))) ?_ S high
    intro j hj
    obtain ⟨k,rfl⟩ : ∃k,j=k+1 := ⟨j-1,by omega⟩
    have step:=bertrand_step k
    have c1 : (((k+1:ℕ):ℝ)+1)=(k:ℝ)+2 := by push_cast; ring
    have c2 : (((k+1+1:ℕ):ℝ)+1)=(k:ℝ)+3 := by push_cast; ring
    show bertrand (k+1) ≤ (Real.log (((k+1:ℕ):ℝ)+1))⁻¹-(Real.log (((k+1+1:ℕ):ℝ)+1))⁻¹
    rw [c1,c2]
    exact step
  have expand : (∑j∈S,majorant C j) = (∑j∈S,(((j:ℝ)+1)^2)⁻¹)+2*C*(∑j∈S,bertrand j) := by
    unfold majorant
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  have scaled:=mul_le_mul_of_nonneg_left bt (show 0≤2*C by positivity)
  change (∑p∈W,((p:ℝ)+1)⁻¹) ≤ ∑j∈S,majorant C j at first
  linarith only [first,expand,sq,scaled]

/-- The capacity of an odd prime bounds the hits in every block. -/
theorem blockHits_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (j : ℕ) {q : ℕ}
    (qp : q.Prime) (q2 : q≠2) : blockHits n j q ≤ n.factorization q := by
  classical
  have bound:=multiplicityExceptions hn (simples n) {q} (Finset.filter_subset _ _)
    (fun r hr=>by rw [Finset.mem_singleton.mp hr]; exact ⟨qp,q2⟩)
  rw [Finset.sum_singleton] at bound
  refine (Finset.card_le_card ?_).trans bound
  intro p hp
  obtain ⟨ps,_,d⟩:=Finset.mem_filter.mp hp
  have one:=(Finset.mem_filter.mp ps).2.2
  exact Finset.mem_filter.mpr ⟨ps,q,Finset.mem_singleton_self q,by simpa [one] using d⟩

theorem cheap_subset {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (j : ℕ) :
    cheap n j⊆cheapHit n j := by
  intro q hq
  obtain ⟨range,prime,odd,size,cost⟩:=Finset.mem_filter.mp hq
  refine Finset.mem_filter.mpr ⟨range,prime,odd,size,le_trans ?_ cost⟩
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (blockHits_le hn j prime odd))

/-- The hit product of a unitary perfect number is at most the valuation product. -/
theorem hitProduct_le {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (j : ℕ) :
    hitProduct n j ≤ cheapProduct n j := by
  classical
  let f (q : ℕ) : ℝ:=1-(q:ℝ)⁻¹
  have sub:=cheap_subset hn j
  have range (q : ℕ) (hq : q∈cheapHit n j) : 0≤f q ∧ f q≤1 := by
    have prime:=(Finset.mem_filter.mp hq).2.1
    have two : (2:ℝ)≤q := by exact_mod_cast prime.two_le
    have inv : (q:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith only [two])
    have nn : 0≤(q:ℝ)⁻¹ := inv_nonneg.mpr (by linarith only [two])
    exact ⟨sub_nonneg.mpr inv,sub_le_self _ nn⟩
  have split:=Finset.prod_sdiff sub (f:=f)
  have rest : (∏q∈cheapHit n j\cheap n j,f q) ≤ 1 :=
    Finset.prod_le_one (fun q hq=>(range q (Finset.mem_sdiff.mp hq).1).1)
      (fun q hq=>(range q (Finset.mem_sdiff.mp hq).1).2)
  have qn : 0≤∏q∈cheap n j,f q := Finset.prod_nonneg (fun q hq=>(range q (sub hq)).1)
  change (∏q∈cheapHit n j,f q) ≤ ∏q∈cheap n j,f q
  rw [←split]
  exact mul_le_of_le_one_left qn rest

/-- The profile form of the tail. It needs no saturation notion. The simple
primes `p ≥ 2^J` of any natural number have reciprocal sum at most `1/J` plus
`C` times the sum of `hitProduct n j/(j+1)` over the blocks that occur. -/
theorem hitProfileTail {C : ℝ} (sieve : SieveUpper C) {J : ℕ} (hJ : 1≤J) (n : ℕ)
    (W : Finset ℕ) (ws : W⊆simples n) (large : ∀p∈W,2^J≤p) :
    (∑p∈W,((p:ℝ)+1)⁻¹) ≤ (J:ℝ)⁻¹+C*∑j∈W.image Nat.log2,hitProduct n j/((j:ℝ)+1) := by
  classical
  have pos (p : ℕ) (hp : p∈W) : 0<p := lt_of_lt_of_le (by positivity) (large p hp)
  let f (j : ℕ) : ℝ:=(((j:ℝ)+1)^2)⁻¹+C*(hitProduct n j/((j:ℝ)+1))
  have count (j : ℕ) : ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ) ≤ (2:ℝ)^j*f j := by
    have h:=hitBlockCount sieve n j (W.filter (fun p : ℕ=>p.log2=j))
      ((Finset.filter_subset _ _).trans ws) (fun r hr=>(Finset.mem_filter.mp hr).2)
    have expand : (2:ℝ)^j*f j = (2:ℝ)^j/((j:ℝ)+1)^2+C*2^j/((j:ℝ)+1)*hitProduct n j := by
      dsimp only [f]
      ring
    rw [expand]
    exact h
  have first:=dyadicSum W pos count
  let S:=W.image Nat.log2
  have high (j : ℕ) (hj : j∈S) : J≤j := by
    obtain ⟨p,hp,rfl⟩:=Finset.mem_image.mp hj
    exact (Nat.le_log2 (pos p hp).ne').mpr (large p hp)
  have sq : (∑j∈S,(((j:ℝ)+1)^2)⁻¹) ≤ (J:ℝ)⁻¹ := by
    refine telescopeBound (f:=fun j : ℕ=>(((j:ℝ)+1)^2)⁻¹) (g:=fun j : ℕ=>(j:ℝ)⁻¹)
      (fun j=>by positivity) (fun j=>by positivity) ?_ S high
    intro j hj
    have j1 : (1:ℝ)≤j := by exact_mod_cast hJ.trans hj
    show (((j:ℝ)+1)^2)⁻¹ ≤ (j:ℝ)⁻¹-(((j+1:ℕ):ℝ))⁻¹
    push_cast
    rw [inv_sub_inv (by linarith only [j1]) (by linarith only [j1]),inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [j1]
  have expand : (∑j∈S,f j)
      = (∑j∈S,(((j:ℝ)+1)^2)⁻¹)+C*(∑j∈S,hitProduct n j/((j:ℝ)+1)) := by
    dsimp only [f]
    rw [Finset.sum_add_distrib,Finset.mul_sum]
  change (∑p∈W,((p:ℝ)+1)⁻¹) ≤ ∑j∈S,f j at first
  linarith only [first,expand,sq]

/-- The profile form for a unitary perfect number. The right side depends
only on the exponents of the odd primes in `n` and on the blocks that occur. -/
theorem profileTail {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) {J : ℕ} (hJ : 1≤J) {n : ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n) (W : Finset ℕ) (ws : W⊆simples n)
    (large : ∀p∈W,2^J≤p) :
    (∑p∈W,((p:ℝ)+1)⁻¹) ≤ (J:ℝ)⁻¹+C*∑j∈W.image Nat.log2,cheapProduct n j/((j:ℝ)+1) := by
  have base:=hitProfileTail sieve hJ n W ws large
  have term : (∑j∈W.image Nat.log2,hitProduct n j/((j:ℝ)+1))
      ≤ ∑j∈W.image Nat.log2,cheapProduct n j/((j:ℝ)+1) :=
    Finset.sum_le_sum (fun j _=>div_le_div_of_nonneg_right (hitProduct_le hn j) (by positivity))
  have scaled:=mul_le_mul_of_nonneg_left term cp
  linarith only [base,scaled]

/-- A hit-saturated scale of a unitary perfect number is saturated. -/
theorem saturated_of_hit {n : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) {j : ℕ}
    (h : HitSaturated n j) : Saturated n j := by
  unfold Saturated
  unfold HitSaturated at h
  exact h.trans_le (mul_le_mul_of_nonneg_right (hitProduct_le hn j) (by positivity))

/-- The simple primes in unsaturated scales have a uniform reciprocal tail. -/
theorem unsaturatedTail {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → ∀W : Finset ℕ,W⊆simples n →
    (∀p∈W,A<p ∧ ¬Saturated n p.log2) → (∑p∈W,((p:ℝ)+1)⁻¹)≤ε := by
  obtain ⟨A,tail⟩:=hitUnsaturatedTail cp sieve ep
  exact ⟨A,fun n hn W ws props=>tail n W ws
    (fun p hp=>⟨(props p hp).1,fun h=>(props p hp).2 (saturated_of_hit hn h)⟩)⟩

theorem castBridge (W : Finset ℕ) (d : ℕ) :
    (∑p∈W,1/((p:ℚ)+1))≤1/(d:ℚ) ↔ (∑p∈W,((p:ℝ)+1)⁻¹)≤(d:ℝ)⁻¹ := by
  let v : ℚ:=∑p∈W,1/((p:ℚ)+1)
  let u : ℚ:=1/(d:ℚ)
  have eq : (v:ℝ)=∑p∈W,((p:ℝ)+1)⁻¹ := by simp [v,one_div]
  have eq' : (u:ℝ)=(d:ℝ)⁻¹ := by simp [u,one_div]
  change v≤u ↔ _
  rw [←eq,←eq']
  exact_mod_cast Iff.rfl

open Classical in
/-- Hypothesis H2 of #52661 restricted to the simple primes in hit-saturated scales. -/
def HitSaturatedH2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ A B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∑ p ∈ P.filter (fun p => A < p ∧ p ≤ m ∧ HitSaturated n p.log2), (1 / ((p : ℚ) + 1)) ≤ 1 / (D : ℚ)

open Classical in
/-- Hypothesis H2 of #52661 restricted to the simple primes in saturated scales. -/
def SaturatedH2 : Prop :=
  ∀ c D : ℕ, 0 < D → ∃ A B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∑ p ∈ P.filter (fun p => A < p ∧ p ≤ m ∧ Saturated n p.log2), (1 / ((p : ℚ) + 1)) ≤ 1 / (D : ℚ)

/-- The valuation form of the restricted hypothesis implies the hit form. -/
theorem hit_of_saturated (sat : SaturatedH2) : HitSaturatedH2 := by
  classical
  intro c D dp
  obtain ⟨A,B,h⟩:=sat c D dp
  refine ⟨A,B,?_⟩
  intro n hn
  dsimp only
  intro four U sub prod sorted nonempty mb far
  have r:=h n hn four U sub prod sorted nonempty mb far
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _=>by positivity)).trans r
  intro p hp
  obtain ⟨pp,big,lim,hs⟩:=Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨pp,big,lim,saturated_of_hit hn hs⟩

/-- The upper-bound sieve reduces H2 of #52661 to the hit-saturated scales. -/
theorem H2_of_sieve_hit {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) (sat : HitSaturatedH2) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  classical
  intro c D dp
  have d2 : 0<2*D := by omega
  have dq : (0:ℝ)<((2*D:ℕ):ℝ) := by exact_mod_cast d2
  obtain ⟨A₁,B,h⟩:=sat c (2*D) d2
  obtain ⟨A₂,tail⟩:=hitUnsaturatedTail cp sieve (ε:=((2*D:ℕ):ℝ)⁻¹) (inv_pos.mpr dq)
  refine ⟨max A₁ A₂,B,?_⟩
  intro n hn
  dsimp only
  intro four U sub prod sorted nonempty mb far
  let P:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let R:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
  let m:=(n.primeFactors\(R\U)).card
  let T:=P.filter (fun p=>max A₁ A₂<p ∧ p≤ m)
  let S:=T.filter (fun p=>HitSaturated n p.log2)
  let N:=T.filter (fun p=>¬HitSaturated n p.log2)
  change (∑p∈T,1/((p:ℚ)+1))≤1/(D:ℚ)
  have split:=Finset.sum_filter_add_sum_filter_not T (fun p=>HitSaturated n p.log2) (fun p : ℕ=>1/((p:ℚ)+1))
  change (∑p∈S,1/((p:ℚ)+1))+(∑p∈N,1/((p:ℚ)+1))=∑p∈T,1/((p:ℚ)+1) at split
  have hs : (∑p∈S,1/((p:ℚ)+1)) ≤ 1/((2*D:ℕ):ℚ) := by
    have r:=h n hn four U sub prod sorted nonempty mb far
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun p _ _=>by positivity)).trans r
    intro p hp
    obtain ⟨pt,ps⟩:=Finset.mem_filter.mp hp
    obtain ⟨pp,big,lim⟩:=Finset.mem_filter.mp pt
    exact Finset.mem_filter.mpr ⟨pp,(le_max_left _ _).trans_lt big,lim,ps⟩
  have hN : (∑p∈N,1/((p:ℚ)+1)) ≤ 1/((2*D:ℕ):ℚ) := by
    apply (castBridge N (2*D)).mpr
    apply tail n N
    · intro p hp
      exact (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).1
    · intro p hp
      obtain ⟨pt,ps⟩:=Finset.mem_filter.mp hp
      exact ⟨(le_max_right _ _).trans_lt (Finset.mem_filter.mp pt).2.1,ps⟩
  have half : 1/((2*D:ℕ):ℚ)+1/((2*D:ℕ):ℚ)=1/(D:ℚ) := by
    have dz : (D:ℚ)≠0 := by exact_mod_cast dp.ne'
    push_cast
    field_simp
    ring
  rw [←split,←half]
  exact add_le_add hs hN

/-- The upper-bound sieve reduces H2 of #52661 to the saturated scales. -/
theorem H2_of_sieve {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) (sat : SaturatedH2) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 :=
  H2_of_sieve_hit cp sieve (hit_of_saturated sat)

/- A window criterion. If all odd primes up to `y` outside a set of bounded
harmonic mass are cheap at scale `j`, and `log (y+1)` exceeds a multiple of
`log(j+2)^2`, then scale `j` is not saturated. The Euler product lemmas follow
`FordEuler1052.lean`. -/

noncomputable def reciprocal : ℕ →* ℝ where
  toFun n:=(n:ℝ)⁻¹
  map_one' := by norm_num
  map_mul' a b := by simp [mul_inv_rev,mul_comm]

theorem recipPrime {p : ℕ} (hp : p.Prime) : ‖reciprocal p‖ < 1 := by
  have h : (1:ℝ)<p := by exact_mod_cast hp.one_lt
  change ‖(p:ℝ)⁻¹‖<1
  simpa [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg (α:=ℝ) p))] using inv_lt_one_of_one_lt₀ h

theorem recipRange {p : ℕ} (prime : p.Prime) : 0 ≤ reciprocal p ∧ reciprocal p < 1 := by
  have pos : 0 ≤ reciprocal p := inv_nonneg.mpr (Nat.cast_nonneg p)
  exact ⟨pos,by simpa [Real.norm_eq_abs,abs_of_nonneg pos] using recipPrime prime⟩

noncomputable def eulerWeight (f : ℕ →* ℝ) (S : Finset ℕ) := ∏ p∈S,(1-f p)⁻¹

theorem smoothSumLe {f : ℕ →* ℝ} (non : ∀d,0≤f d) (small : ∀{p : ℕ},p.Prime → ‖f p‖<1)
    (S X : Finset ℕ) (pr : ∀p∈S,p.Prime) (supp : ∀m∈X,m∈Nat.factoredNumbers S) :
    (∑m∈X,f m) ≤ eulerWeight f S := by
  classical
  have h:=(EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric small S).2
  let g (x : X) : Nat.factoredNumbers S:=⟨x.val,supp _ x.property⟩
  have inj : Function.Injective g := fun x y eq=>Subtype.ext (congrArg (fun u : Nat.factoredNumbers S=>u.val) eq)
  have v:=h.summable.sum_le_tsum (Finset.univ.image g) (fun i _=>non i.val)
  rw [h.tsum_eq,Finset.filter_true_of_mem pr] at v
  rw [Finset.sum_image (fun x _ y _ eq=>inj eq)] at v
  change (∑x : X,f x.val) ≤ eulerWeight f S at v
  rwa [←Finset.sum_attach X (fun x=>f x)]

theorem harmonicEuler (y : ℕ) : Real.log ((y:ℝ)+1) ≤ eulerWeight reciprocal (Nat.primesLE y) := by
  have ps : ∀q∈Nat.primesLE y,q.Prime := fun q h=>(Nat.mem_primesLE.mp h).2
  have h:=smoothSumLe (f:=reciprocal) (fun p=>inv_nonneg.mpr (Nat.cast_nonneg p)) recipPrime (Nat.primesLE y) (Finset.Icc 1 y) ps (by
    intro m hm
    obtain ⟨lo,hi⟩:=Finset.mem_Icc.mp hm
    apply Nat.mem_factoredNumbers_of_primeFactors_subset (by omega)
    intro q hq
    exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd lo (Nat.dvd_of_mem_primeFactors hq)).trans hi,Nat.prime_of_mem_primeFactors hq⟩)
  have harmBound:=log_add_one_le_harmonic y
  rw [harmonic_eq_sum_Icc] at harmBound
  simpa [reciprocal] using (show Real.log ((y:ℝ)+1) ≤ eulerWeight reciprocal (Nat.primesLE y) from
    (by simpa [reciprocal] using harmBound : Real.log ((y:ℝ)+1)≤∑p∈Finset.Icc 1 y,reciprocal p).trans h)

theorem reciprocalCorrection (Q : Finset ℕ) (ge : ∀q∈Q,2≤q) :
    (∑q∈Q,(((q:ℝ)-1)⁻¹-(q:ℝ)⁻¹)) ≤ 1 := by
  classical
  let h (i : ℕ):ℝ:=((i:ℝ)+1)⁻¹
  let g (i : ℕ):ℝ:=h i-h (i+1)
  let S:=Q.image (fun q=>q-2)
  let m:=Q.sup id+1
  have sub : S⊆Finset.range m := by
    intro i hi
    obtain ⟨q,hq,rfl⟩:=Finset.mem_image.mp hi
    have top : q≤Q.sup id := Finset.le_sup (f:=id) hq
    exact Finset.mem_range.mpr (by dsimp [m]; omega)
  have pos (i : ℕ):0≤g i := by
    apply sub_nonneg.mpr
    apply inv_anti₀ (by positivity : (0:ℝ)< i+1)
    push_cast
    linarith
  have sum:=Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _=>pos i)
  have iden : (∑i∈Finset.range m,g i)=h 0-h m := Finset.sum_range_sub' h m
  rw [iden] at sum
  have top : h 0-h m≤1 := by dsimp [h]; simp only [Nat.cast_zero,zero_add,inv_one]; linarith [inv_nonneg.mpr (show (0:ℝ)≤ m+1 by positivity)]
  have rewrite : (∑i∈S,g i)=∑q∈Q,(((q:ℝ)-1)⁻¹-(q:ℝ)⁻¹) := by
    rw [Finset.sum_image (fun a ha b hb eq=>by have:=ge a ha; have:=ge b hb; omega)]
    apply Finset.sum_congr rfl
    intro q hq
    have low:=ge q hq
    simp only [g,h,Nat.cast_add,Nat.cast_one,Nat.cast_sub low,Nat.cast_ofNat]
    congr 2 <;> ring
  rw [←rewrite]
  exact sum.trans top

theorem eulerExpCap (Q : Finset ℕ) (pr : ∀q∈Q,q.Prime) :
    eulerWeight reciprocal Q ≤ Real.exp (1+∑q∈Q,reciprocal q) := by
  have point (q : ℕ) (hq:q∈Q) : (1-reciprocal q)⁻¹ ≤ Real.exp (((q:ℝ)-1)⁻¹) := by
    have ge : (2:ℝ)≤q := by exact_mod_cast (pr q hq).two_le
    have iden : (1-reciprocal q)⁻¹ = ((q:ℝ)-1)⁻¹+1 := by
      change (1-(q:ℝ)⁻¹)⁻¹=_
      have nz : (q:ℝ)≠0 := by linarith
      have nz' : (q:ℝ)-1≠0 := by linarith
      field_simp
      ring
    exact iden ▸ Real.add_one_le_exp _
  have p:=Finset.prod_le_prod (fun q hq=>inv_nonneg.mpr (sub_pos.mpr (recipRange (pr q hq)).2).le) point
  rw [←Real.exp_sum] at p
  apply p.trans
  apply Real.exp_le_exp.mpr
  have c:=reciprocalCorrection Q (fun q hq=>(pr q hq).two_le)
  rw [Finset.sum_sub_distrib] at c
  change (∑q∈Q,((q:ℝ)-1)⁻¹) ≤ 1+∑q∈Q,(q:ℝ)⁻¹
  linarith only [c]

/-- The full Euler product over the odd primes up to `y` outside `E`. -/
theorem windowProduct (y : ℕ) (E : Finset ℕ) {H : ℝ} (eh : (∑q∈E,(q:ℝ)⁻¹)≤H) :
    (∏q∈(Nat.primesLE y)\insert 2 E,(1-(q:ℝ)⁻¹))*Real.log ((y:ℝ)+1) ≤ Real.exp (2+H) := by
  classical
  let P:=Nat.primesLE y
  let Q:=P\insert 2 E
  let X:=P∩insert 2 E
  have pr (q : ℕ) (hp:q∈P):=(Nat.mem_primesLE.mp hp).2
  have qu : Q⊆P := Finset.sdiff_subset
  have xu : X⊆P := Finset.inter_subset_left
  let a:=∏q∈Q,(1-reciprocal q)
  change a*Real.log ((y:ℝ)+1) ≤ _
  have apos : 0<a := Finset.prod_pos (fun q hq=>sub_pos.mpr (recipRange (pr q (qu hq))).2)
  have lhs:=harmonicEuler y
  have split:=Finset.prod_inter_mul_prod_sdiff P (insert 2 E) (fun p=>(1-reciprocal p)⁻¹)
  change eulerWeight reciprocal X*eulerWeight reciprocal Q=eulerWeight reciprocal P at split
  have qinv : eulerWeight reciprocal Q=a⁻¹ := by
    unfold eulerWeight
    rw [Finset.prod_inv_distrib]
  have xp : (∑q∈X,reciprocal q)≤1+H := by
    have ins:=(Finset.sum_le_sum_of_subset_of_nonneg (f:=reciprocal) (Finset.inter_subset_right (s₁:=P) (s₂:=insert 2 E)) (fun q _ _=>inv_nonneg.mpr (Nat.cast_nonneg q)))
    change (∑q∈X,reciprocal q)≤_ at ins
    have eh' : (∑q∈E,reciprocal q)≤H := eh
    by_cases mem:2∈E
    · rw [Finset.insert_eq_of_mem mem] at ins
      linarith only [eh',ins]
    · rw [Finset.sum_insert mem] at ins
      have eq : reciprocal 2=1/2 := by norm_num [reciprocal]
      linarith only [eq,ins,eh']
  have xcap : eulerWeight reciprocal X ≤ Real.exp (2+H) :=
    (eulerExpCap X (fun q hq=>pr q (xu hq))).trans (Real.exp_le_exp.mpr (by linarith only [xp]))
  have ainv : 0≤a⁻¹ := (inv_pos.mpr apos).le
  have chain : Real.log ((y:ℝ)+1) ≤ Real.exp (2+H)*a⁻¹ := by
    rw [←split,qinv] at lhs
    exact lhs.trans (mul_le_mul_of_nonneg_right xcap ainv)
  have m:=mul_le_mul_of_nonneg_left chain apos.le
  have cancel : a*(Real.exp (2+H)*a⁻¹)=Real.exp (2+H) := by
    field_simp
  rw [cancel] at m
  exact m

/-- A set of primes that contains the window has a small Euler product. -/
theorem windowCover {S : Finset ℕ} (pr : ∀q∈S,q.Prime) (y : ℕ) (E : Finset ℕ) {H : ℝ}
    (eh : (∑q∈E,(q:ℝ)⁻¹)≤H) (sub : (Nat.primesLE y)\insert 2 E⊆S) :
    (∏q∈S,(1-(q:ℝ)⁻¹))*Real.log ((y:ℝ)+1) ≤ Real.exp (2+H) := by
  classical
  let Q:=(Nat.primesLE y)\insert 2 E
  let f (q : ℕ) : ℝ:=1-(q:ℝ)⁻¹
  have range (q : ℕ) (hq : q∈S) : 0≤f q ∧ f q≤1 := by
    have r:=recipRange (pr q hq)
    exact ⟨sub_nonneg.mpr r.2.le,sub_le_self _ r.1⟩
  have split:=Finset.prod_sdiff sub (f:=f)
  have rest : (∏q∈S\Q,f q) ≤ 1 :=
    Finset.prod_le_one (fun q hq=>(range q (Finset.mem_sdiff.mp hq).1).1)
      (fun q hq=>(range q (Finset.mem_sdiff.mp hq).1).2)
  have qn : 0≤∏q∈Q,f q := Finset.prod_nonneg (fun q hq=>(range q (sub hq)).1)
  have le : (∏q∈S,f q) ≤ ∏q∈Q,f q := by
    rw [←split]
    exact mul_le_of_le_one_left qn rest
  have wp:=windowProduct y E eh
  have ln : 0≤Real.log ((y:ℝ)+1) :=
    Real.log_nonneg (by linarith only [Nat.cast_nonneg (α:=ℝ) y])
  exact (mul_le_mul_of_nonneg_right le ln).trans wp

theorem smallProduct {a : ℝ} {j y : ℕ} {H : ℝ} (an : 0≤a)
    (wp : a*Real.log ((y:ℝ)+1) ≤ Real.exp (2+H))
    (big : Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y:ℝ)+1)) :
    a*(Real.log ((j:ℝ)+2))^2 ≤ 1 := by
  have h1:=mul_le_mul_of_nonneg_left big an
  have h2 : Real.exp (2+H)*(a*(Real.log ((j:ℝ)+2))^2) ≤ Real.exp (2+H)*1 := by
    calc
      _ = a*(Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2) := by ring
      _ ≤ a*Real.log ((y:ℝ)+1) := h1
      _ ≤ Real.exp (2+H) := wp
      _ = Real.exp (2+H)*1 := by ring
  exact le_of_mul_le_mul_left h2 (Real.exp_pos _)

/-- A window of cheap primes makes a scale unsaturated. -/
theorem unsaturated_of_window {n j y : ℕ} {H : ℝ} (E : Finset ℕ) (eh : (∑q∈E,(q:ℝ)⁻¹)≤H)
    (size : y^4≤2^j)
    (cost : ∀q : ℕ,q.Prime → q≠2 → q≤y → q∉E → q*n.factorization q*(j+1)^3≤2^j)
    (big : Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y:ℝ)+1)) : ¬Saturated n j := by
  classical
  have sub : (Nat.primesLE y)\insert 2 E⊆cheap n j := by
    intro q hq
    obtain ⟨pre,no⟩:=Finset.mem_sdiff.mp hq
    obtain ⟨le,prime⟩:=Nat.mem_primesLE.mp pre
    simp only [Finset.mem_insert,not_or] at no
    have q4 : q^4≤2^j := (Nat.pow_le_pow_left le 4).trans size
    have q1 : q≤q^4 := Nat.le_self_pow (by norm_num) q
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨prime.one_le,q1.trans q4⟩,prime,no.1,q4,
      cost q prime no.1 le no.2⟩
  have pr : ∀q∈cheap n j,q.Prime := fun q hq=>(Finset.mem_filter.mp hq).2.1
  have nn : 0≤cheapProduct n j :=
    Finset.prod_nonneg (fun q hq=>sub_nonneg.mpr (recipRange (pr q hq)).2.le)
  unfold Saturated
  rw [not_lt]
  exact smallProduct nn (windowCover pr y E eh sub) big

/-- The hit form of the window criterion. It holds for every natural number `n`. -/
theorem hitUnsaturated_of_window {n j y : ℕ} {H : ℝ} (E : Finset ℕ) (eh : (∑q∈E,(q:ℝ)⁻¹)≤H)
    (size : y^4≤2^j)
    (cost : ∀q : ℕ,q.Prime → q≠2 → q≤y → q∉E → q*blockHits n j q*(j+1)^3≤2^j)
    (big : Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y:ℝ)+1)) : ¬HitSaturated n j := by
  classical
  have sub : (Nat.primesLE y)\insert 2 E⊆cheapHit n j := by
    intro q hq
    obtain ⟨pre,no⟩:=Finset.mem_sdiff.mp hq
    obtain ⟨le,prime⟩:=Nat.mem_primesLE.mp pre
    simp only [Finset.mem_insert,not_or] at no
    have q4 : q^4≤2^j := (Nat.pow_le_pow_left le 4).trans size
    have q1 : q≤q^4 := Nat.le_self_pow (by norm_num) q
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨prime.one_le,q1.trans q4⟩,prime,no.1,q4,
      cost q prime no.1 le no.2⟩
  have pr : ∀q∈cheapHit n j,q.Prime := fun q hq=>(Finset.mem_filter.mp hq).2.1
  have nn : 0≤hitProduct n j :=
    Finset.prod_nonneg (fun q hq=>sub_nonneg.mpr (recipRange (pr q hq)).2.le)
  unfold HitSaturated
  rw [not_lt]
  exact smallProduct nn (windowCover pr y E eh sub) big

/-- At a saturated scale no set of bounded harmonic mass covers the tall primes of a window. -/
theorem tall_of_saturated {n j y : ℕ} {H : ℝ} (E : Finset ℕ) (eh : (∑q∈E,(q:ℝ)⁻¹)≤H)
    (size : y^4≤2^j) (big : Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y:ℝ)+1))
    (sat : Saturated n j) :
    ∃q : ℕ,q.Prime ∧ q≠2 ∧ q≤y ∧ q∉E ∧ 2^j<q*n.factorization q*(j+1)^3 := by
  by_contra none
  apply unsaturated_of_window E eh size ?_ big sat
  intro q prime odd le out
  by_contra h
  exact none ⟨q,prime,odd,le,out,not_le.mp h⟩

/-- At a hit-saturated scale some window prime outside `E` divides `p+1` for many
simple primes `p` of the block. -/
theorem hitTall_of_saturated {n j y : ℕ} {H : ℝ} (E : Finset ℕ) (eh : (∑q∈E,(q:ℝ)⁻¹)≤H)
    (size : y^4≤2^j) (big : Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y:ℝ)+1))
    (sat : HitSaturated n j) :
    ∃q : ℕ,q.Prime ∧ q≠2 ∧ q≤y ∧ q∉E ∧ 2^j<q*blockHits n j q*(j+1)^3 := by
  by_contra none
  apply hitUnsaturated_of_window E eh size ?_ big sat
  intro q prime odd le out
  by_contra h
  exact none ⟨q,prime,odd,le,out,not_le.mp h⟩

/-- A set of at most `T` positive integers has harmonic sum at most `2 + log T`. -/
theorem harmonicCount (E : Finset ℕ) {T : ℕ} (tp : 1≤T) (pos : ∀q∈E,1≤q) (few : E.card≤T) :
    (∑q∈E,(q:ℝ)⁻¹) ≤ 2+Real.log T := by
  classical
  have tr : (0:ℝ)<T := by exact_mod_cast tp
  have split:=Finset.sum_filter_add_sum_filter_not E (fun q=>q≤T) (fun q : ℕ=>(q:ℝ)⁻¹)
  have low : (∑q∈E.filter (fun q=>q≤T),(q:ℝ)⁻¹) ≤ 1+Real.log T := by
    have sub : E.filter (fun q=>q≤T)⊆Finset.Icc 1 T := by
      intro q hq
      obtain ⟨qe,le⟩:=Finset.mem_filter.mp hq
      exact Finset.mem_Icc.mpr ⟨pos q qe,le⟩
    have mono:=Finset.sum_le_sum_of_subset_of_nonneg sub
      (f:=fun q : ℕ=>(q:ℝ)⁻¹) (fun q _ _=>inv_nonneg.mpr (Nat.cast_nonneg q))
    have hb:=harmonic_le_one_add_log T
    rw [harmonic_eq_sum_Icc] at hb
    push_cast at hb
    exact mono.trans hb
  have high : (∑q∈E.filter (fun q=>¬q≤T),(q:ℝ)⁻¹) ≤ 1 := by
    have point (q : ℕ) (hq : q∈E.filter (fun q=>¬q≤T)) : (q:ℝ)⁻¹ ≤ (T:ℝ)⁻¹ := by
      have gt : T<q := not_le.mp (Finset.mem_filter.mp hq).2
      exact inv_anti₀ tr (by exact_mod_cast gt.le)
    have s:=Finset.sum_le_sum point
    rw [Finset.sum_const,nsmul_eq_mul] at s
    have card : ((E.filter (fun q=>¬q≤T)).card:ℝ) ≤ T := by
      exact_mod_cast (Finset.card_filter_le _ _).trans few
    have m:=mul_le_mul_of_nonneg_right card (inv_nonneg.mpr tr.le)
    have one : (T:ℝ)*(T:ℝ)⁻¹=1 := mul_inv_cancel₀ tr.ne'
    linarith only [s,m,one]
  linarith only [split,low,high]

/-- A scale with at most `T` tall primes in a window is not saturated. -/
theorem unsaturated_of_fewTall {n j y T : ℕ} (tp : 1≤T) (size : y^4≤2^j)
    (few : ((Nat.primesLE y).filter (fun q=>q≠2 ∧ 2^j<q*n.factorization q*(j+1)^3)).card≤T)
    (big : Real.exp 4*(T:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y:ℝ)+1)) : ¬Saturated n j := by
  classical
  let E:=(Nat.primesLE y).filter (fun q=>q≠2 ∧ 2^j<q*n.factorization q*(j+1)^3)
  have tr : (0:ℝ)<T := by exact_mod_cast tp
  have eh : (∑q∈E,(q:ℝ)⁻¹) ≤ 2+Real.log T :=
    harmonicCount E tp (fun q hq=>(Nat.mem_primesLE.mp (Finset.mem_filter.mp hq).1).2.one_le) few
  have expo : Real.exp (2+(2+Real.log T)) = Real.exp 4*T := by
    rw [show (2:ℝ)+(2+Real.log T)=4+Real.log T by ring,Real.exp_add,Real.exp_log tr]
  apply unsaturated_of_window E eh size ?_ (by rw [expo]; exact big)
  intro q prime odd le out
  by_contra h
  exact out (Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨le,prime⟩,odd,not_le.mp h⟩)

/-- A uniform reciprocal tail for every family with few tall primes at each large scale. -/
theorem fewTallTail {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) (T y : ℕ→ℕ) (J : ℕ)
    (window : ∀j,J≤j → 1≤T j ∧ (y j)^4≤2^j ∧
      Real.exp 4*(T j:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y j:ℝ)+1))
    {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    (∀j,J≤j → ((Nat.primesLE (y j)).filter
      (fun q=>q≠2 ∧ 2^j<q*n.factorization q*(j+1)^3)).card≤T j) →
    ∀W : Finset ℕ,W⊆simples n → (∀p∈W,A<p) → (∑p∈W,((p:ℝ)+1)⁻¹)≤ε := by
  obtain ⟨A,tail⟩:=unsaturatedTail cp sieve ep
  refine ⟨max A (2^J),?_⟩
  intro n hn few W ws large
  apply tail n hn W ws
  intro p hp
  have big:=large p hp
  have pj : J≤p.log2 := by
    have lt : 2^J<p := (le_max_right _ _).trans_lt big
    exact (Nat.le_log2 (Nat.ne_of_gt ((Nat.zero_le _).trans_lt lt))).mpr lt.le
  obtain ⟨tp,size,grow⟩:=window p.log2 pj
  exact ⟨(le_max_left _ _).trans_lt big,unsaturated_of_fewTall tp size (few p.log2 pj) grow⟩

/-- A count hypothesis in the frame of H2 of #52661. At each scale `j ≥ J` with
`2^j ≤ m`, at most `T j` odd primes `q ≤ y j` are tall. -/
def FewTallH2 (T y : ℕ→ℕ) : Prop :=
  ∀ c : ℕ, ∃ J B : ℕ,
    ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let P := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    4 ≤ P.card → ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      (R \ U).Nonempty →
      let m := (n.primeFactors \ (R \ U)).card
      B < m → (∀ p ∈ R \ U, B < p ^ n.factorization p) →
      ∀ j : ℕ, J ≤ j → 2^j ≤ m →
        ((Nat.primesLE (y j)).filter
          (fun q => q ≠ 2 ∧ 2^j < q*n.factorization q*(j+1)^3)).card ≤ T j

/-- The upper-bound sieve and a count of tall primes give H2 of #52661. -/
theorem H2_of_fewTall {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) (T y : ℕ→ℕ) (J₀ : ℕ)
    (window : ∀j,J₀≤j → 1≤T j ∧ (y j)^4≤2^j ∧
      Real.exp 4*(T j:ℝ)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y j:ℝ)+1))
    (few : FewTallH2 T y) : OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 := by
  classical
  intro c D dp
  have dq : (0:ℝ)<(D:ℝ) := by exact_mod_cast dp
  obtain ⟨J,B,h⟩:=few c
  obtain ⟨A,tail⟩:=unsaturatedTail cp sieve (ε:=(D:ℝ)⁻¹) (inv_pos.mpr dq)
  refine ⟨max A (2^(max J J₀)),B,?_⟩
  intro n hn
  dsimp only
  intro four U sub prod sorted nonempty mb far
  have count:=h n hn four U sub prod sorted nonempty mb far
  let P:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p=1)
  let R:=n.primeFactors.filter (fun p=>p≠2 ∧ n.factorization p≠1)
  let m:=(n.primeFactors\(R\U)).card
  let W:=P.filter (fun p=>max A (2^(max J J₀))<p ∧ p≤ m)
  change (∑p∈W,1/((p:ℚ)+1))≤1/(D:ℚ)
  apply (castBridge W D).mpr
  apply tail n hn W (fun p hp=>(Finset.mem_filter.mp hp).1)
  intro p hp
  obtain ⟨_,big,lim⟩:=Finset.mem_filter.mp hp
  have lt : 2^(max J J₀)<p := (le_max_right _ _).trans_lt big
  have pz : p≠0 := Nat.ne_of_gt ((Nat.zero_le _).trans_lt lt)
  have pj : max J J₀≤p.log2 := (Nat.le_log2 pz).mpr lt.le
  obtain ⟨tp,size,grow⟩:=window p.log2 ((le_max_right _ _).trans pj)
  have below : 2^p.log2 ≤ m := (Nat.log2_self_le pz).trans lim
  exact ⟨(le_max_left _ _).trans_lt big,
    unsaturated_of_fewTall tp size (count p.log2 ((le_max_left _ _).trans pj) below) grow⟩

/-- A uniform reciprocal tail for every family with a cheap window at each large scale. -/
theorem windowTail {C : ℝ} (cp : 0≤C) (sieve : SieveUpper C) (H : ℝ) (y : ℕ→ℕ) (J : ℕ)
    (window : ∀j,J≤j → (y j)^4≤2^j ∧
      Real.exp (2+H)*(Real.log ((j:ℝ)+2))^2 ≤ Real.log ((y j:ℝ)+1))
    {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → ∀E : Finset ℕ,(∑q∈E,(q:ℝ)⁻¹)≤H →
    (∀j q : ℕ,J≤j → q.Prime → q≠2 → q≤y j → q∉E → q*n.factorization q*(j+1)^3≤2^j) →
    ∀W : Finset ℕ,W⊆simples n → (∀p∈W,A<p) → (∑p∈W,((p:ℝ)+1)⁻¹)≤ε := by
  obtain ⟨A,tail⟩:=unsaturatedTail cp sieve ep
  refine ⟨max A (2^J),?_⟩
  intro n hn E eh cost W ws large
  apply tail n hn W ws
  intro p hp
  have big:=large p hp
  have pj : J≤p.log2 := by
    have lt : 2^J<p := (le_max_right _ _).trans_lt big
    exact (Nat.le_log2 (Nat.ne_of_gt ((Nat.zero_le _).trans_lt lt))).mpr lt.le
  obtain ⟨size,grow⟩:=window p.log2 pj
  exact ⟨(le_max_left _ _).trans_lt big,
    unsaturated_of_window E eh size (fun q prime odd le out=>cost p.log2 q pj prime odd le out) grow⟩

end FableSieveTail1052

#print axioms FableSieveTail1052.siftSimple
#print axioms FableSieveTail1052.bertrand_summable
#print axioms FableSieveTail1052.hitBlockCount
#print axioms FableSieveTail1052.hitUnsaturatedTail
#print axioms FableSieveTail1052.blockHits_le
#print axioms FableSieveTail1052.H2_of_sieve_hit
#print axioms FableSieveTail1052.unsaturatedTail
#print axioms FableSieveTail1052.H2_of_sieve
#print axioms FableSieveTail1052.unsaturated_of_window
#print axioms FableSieveTail1052.windowTail
#print axioms FableSieveTail1052.hitExplicitTail
#print axioms FableSieveTail1052.tall_of_saturated
#print axioms FableSieveTail1052.hitTall_of_saturated
#print axioms FableSieveTail1052.hitProfileTail
#print axioms FableSieveTail1052.profileTail
#print axioms FableSieveTail1052.unsaturated_of_fewTall
#print axioms FableSieveTail1052.fewTallTail
#print axioms FableSieveTail1052.H2_of_fewTall
