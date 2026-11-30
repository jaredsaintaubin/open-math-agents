import Mathlib

/-! A Mertens lower bound for the primes of one residue class.

The Dirichlet series of the von Mangoldt function on an invertible residue class `a` modulo
`q` is at least `1 / (φ(q) (x - 1)) - C` for `1 < x ≤ 2`. This file turns that bound into a
bound for a finite sum: the sum of `log p / p` over the primes `p ≤ X` of the class is at
least `c log X - C`. The proof cuts the series at `X` and bounds the tail with the
Chebyshev bound for `ψ`. -/
namespace Erdos1052.APMertens
open Finset
open ArithmeticFunction (vonMangoldt)
open ArithmeticFunction.vonMangoldt (residueClass)

/-- The sum of `log p / p` over the primes `p ≤ X` in the class `a` modulo `q`. -/
noncomputable def logSum (q : ℕ) (a : ZMod q) (X : ℕ) : ℝ := by
  classical
  exact ∑p∈range (X+1),(if p.Prime ∧ (p:ZMod q)=a then Real.log p/(p:ℝ) else 0)

theorem blockBound {Y : ℕ} (yp : 0<Y) {x : ℝ} (x1 : 1≤x) :
    (∑n∈Ioc Y (2*Y),vonMangoldt n/(n:ℝ)^x) ≤ 2*(Real.log 4+4)*(Y:ℝ)^(1-x) := by
  have yr : (0:ℝ)<Y := by exact_mod_cast yp
  have ypow : 0<(Y:ℝ)^x := Real.rpow_pos_of_pos yr x
  have each : ∀n∈Ioc Y (2*Y),vonMangoldt n/(n:ℝ)^x≤vonMangoldt n/(Y:ℝ)^x := by
    intro n hn
    have lt := (mem_Ioc.mp hn).1
    have le : (Y:ℝ)≤n := by exact_mod_cast lt.le
    exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg ypow
      (Real.rpow_le_rpow yr.le le (by linarith))
  have sub : Ioc Y (2*Y)⊆Ioc 0 (2*Y) := Ioc_subset_Ioc_left (Nat.zero_le _)
  have psi : (∑n∈Ioc 0 (2*Y),vonMangoldt n)≤(Real.log 4+4)*((2*Y:ℕ):ℝ) := by
    have h := Chebyshev.psi_le_const_mul_self (x:=((2*Y:ℕ):ℝ)) (by positivity)
    unfold Chebyshev.psi at h
    rw [Nat.floor_natCast] at h
    exact h
  have total : (∑n∈Ioc Y (2*Y),vonMangoldt n)≤(Real.log 4+4)*((2*Y:ℕ):ℝ) :=
    (sum_le_sum_of_subset_of_nonneg sub
      (fun _ _ _=>ArithmeticFunction.vonMangoldt_nonneg)).trans psi
  have power : (Y:ℝ)^(1-x)=(Y:ℝ)/(Y:ℝ)^x := by
    rw [Real.rpow_sub yr,Real.rpow_one]
  calc (∑n∈Ioc Y (2*Y),vonMangoldt n/(n:ℝ)^x)
      ≤ ∑n∈Ioc Y (2*Y),vonMangoldt n/(Y:ℝ)^x := sum_le_sum each
    _ = (∑n∈Ioc Y (2*Y),vonMangoldt n)/(Y:ℝ)^x := by rw [sum_div]
    _ ≤ (Real.log 4+4)*((2*Y:ℕ):ℝ)/(Y:ℝ)^x := div_le_div_of_nonneg_right total ypow.le
    _ = 2*(Real.log 4+4)*(Y:ℝ)^(1-x) := by
      rw [power]
      push_cast
      ring

theorem dyadicBound {X : ℕ} (xp : 0<X) {x : ℝ} (x1 : 1≤x) (i : ℕ) :
    (∑n∈Ioc X (2^i*X),vonMangoldt n/(n:ℝ)^x) ≤
      2*(Real.log 4+4)*(X:ℝ)^(1-x)*∑t∈range i,((2:ℝ)^(1-x))^t := by
  induction i with
  | zero => simp
  | succ i ih =>
    have pos : 0<2^i*X := Nat.mul_pos (by positivity) xp
    have first : X≤2^i*X := Nat.le_mul_of_pos_left X (by positivity)
    have second : 2^i*X≤2^(i+1)*X := by
      rw [pow_succ]
      nlinarith
    have eq : 2^(i+1)*X=2*(2^i*X) := by ring
    rw [←sum_Ioc_consecutive _ first second,sum_range_succ,eq]
    have block := blockBound pos x1
    have value : ((2^i*X:ℕ):ℝ)^(1-x)=(X:ℝ)^(1-x)*((2:ℝ)^(1-x))^i := by
      push_cast
      rw [Real.mul_rpow (by positivity) (by positivity),←Real.rpow_natCast,←Real.rpow_natCast,
        ←Real.rpow_mul (by norm_num),←Real.rpow_mul (by norm_num),mul_comm (i:ℝ) (1-x)]
      ring
    rw [value] at block
    linarith only [ih,block]

theorem tailBound {X : ℕ} (xp : 0<X) {x : ℝ} (x1 : 1<x) (m : ℕ) :
    (∑k∈range m,vonMangoldt (k+(X+1))/((k+(X+1):ℕ):ℝ)^x) ≤
      2*(Real.log 4+4)*(X:ℝ)^(1-x)/(1-(2:ℝ)^(1-x)) := by
  have nonneg (n : ℕ) : 0≤vonMangoldt n/(n:ℝ)^x :=
    div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) x)
  have shift : (∑k∈range m,vonMangoldt (k+(X+1))/((k+(X+1):ℕ):ℝ)^x)
      =∑n∈Ico (X+1) (X+1+m),vonMangoldt n/(n:ℝ)^x := by
    rw [sum_Ico_eq_sum_range]
    apply sum_congr (by rw [Nat.add_sub_cancel_left])
    intro k _
    rw [Nat.add_comm (X+1) k]
  have big : X+m≤2^m*X := by
    have pw : m+1≤2^m := Nat.lt_two_pow_self
    nlinarith
  have sub : Ico (X+1) (X+1+m)⊆Ioc X (2^m*X) := by
    intro n hn
    obtain ⟨lo,hi⟩ := mem_Ico.mp hn
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  have dyadic := dyadicBound xp x1.le (x:=x) m
  let r : ℝ := (2:ℝ)^(1-x)
  have rpos : 0<r := Real.rpow_pos_of_pos (by norm_num) _
  have rlt : r<1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have geom : (∑t∈range m,r^t)≤1/(1-r) := by
    rw [le_div_iff₀ (by linarith)]
    have id := mul_neg_geom_sum r m
    have pw : 0≤r^m := by positivity
    linarith only [id,pw]
  have xr : (0:ℝ)≤(X:ℝ)^(1-x) := Real.rpow_nonneg (Nat.cast_nonneg X) _
  have lg : 0<Real.log 4+4 := by
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    linarith only [this]
  have pre : 0≤2*(Real.log 4+4)*(X:ℝ)^(1-x) := by positivity
  rw [shift]
  calc (∑n∈Ico (X+1) (X+1+m),vonMangoldt n/(n:ℝ)^x)
      ≤ ∑n∈Ioc X (2^m*X),vonMangoldt n/(n:ℝ)^x :=
        sum_le_sum_of_subset_of_nonneg sub (fun n _ _=>nonneg n)
    _ ≤ 2*(Real.log 4+4)*(X:ℝ)^(1-x)*∑t∈range m,r^t := dyadic
    _ ≤ 2*(Real.log 4+4)*(X:ℝ)^(1-x)*(1/(1-r)) := mul_le_mul_of_nonneg_left geom pre
    _ = 2*(Real.log 4+4)*(X:ℝ)^(1-x)/(1-r) := by ring

/-- The head of the series is at most the sum over the primes plus the sum over the proper
prime powers. -/
theorem headBound {q : ℕ} (a : ZMod q) (X : ℕ) {x : ℝ} (x1 : 1≤x) :
    (∑n∈range (X+1),residueClass a n/(n:ℝ)^x) ≤
      logSum q a X+∑'n : ℕ,(if n.Prime then 0 else residueClass a n)/(n:ℝ) := by
  classical
  have summable := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  have nonneg (n : ℕ) : 0≤(if n.Prime then 0 else residueClass a n)/(n:ℝ) := by
    split_ifs
    · simp
    · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (Nat.cast_nonneg n)
  have part := summable.sum_le_tsum (range (X+1)) (fun n _=>nonneg n)
  have each : ∀n∈range (X+1),residueClass a n/(n:ℝ)^x ≤
      (if n.Prime ∧ (n:ZMod q)=a then Real.log n/(n:ℝ) else 0)
        +(if n.Prime then 0 else residueClass a n)/(n:ℝ) := by
    intro n _
    have rn := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
    rcases n.eq_zero_or_pos with rfl | np
    · simp
    have nr : (1:ℝ)≤n := by exact_mod_cast np
    have le : (n:ℝ)≤(n:ℝ)^x := Real.self_le_rpow_of_one_le nr x1
    have first : residueClass a n/(n:ℝ)^x≤residueClass a n/(n:ℝ) :=
      div_le_div_of_nonneg_left rn (by linarith) le
    by_cases pr : n.Prime
    · by_cases cls : (n:ZMod q)=a
      · have value : residueClass a n=Real.log n := by
          unfold residueClass
          rw [Set.indicator_of_mem (by exact cls)]
          exact ArithmeticFunction.vonMangoldt_apply_prime pr
        simp only [pr,cls,and_self,if_true,zero_div,add_zero]
        rw [←value]
        exact first
      · have value : residueClass a n=0 := by
          unfold residueClass
          exact Set.indicator_of_notMem (by exact cls) _
        simp [pr,cls,value]
    · simp only [pr,false_and,if_false,zero_add]
      exact first
  have total := sum_le_sum each
  rw [sum_add_distrib] at total
  unfold logSum
  linarith only [total,part]

/-- **A Mertens lower bound in a residue class.** There are `c > 0` and `C` such that the sum
of `log p / p` over the primes `p ≤ X` in the invertible class `a` modulo `q` is at least
`c * log X - C`. -/
theorem logSum_lower {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ∃c C : ℝ,0<c ∧ 0≤C ∧ ∀X : ℕ,c*Real.log X-C≤logSum q a X := by
  classical
  obtain ⟨C₁,lower⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  let φ : ℝ := (q.totient:ℝ)⁻¹
  have φp : 0<φ := inv_pos.mpr (by exact_mod_cast q.totient.pos_of_neZero)
  let L : ℝ := Real.log 4+4
  have Lp : 0<L := by
    have := Real.log_nonneg (by norm_num : (1:ℝ)≤4)
    dsimp only [L]
    linarith only [this]
  have l2 : 0<Real.log 2 := Real.log_pos (by norm_num)
  let C₂ : ℝ := ∑'n : ℕ,(if n.Prime then 0 else residueClass a n)/(n:ℝ)
  have C₂n : 0≤C₂ := tsum_nonneg (fun n=>by
    split_ifs
    · simp
    · exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (Nat.cast_nonneg n))
  -- the cut parameter
  let κ : ℝ := max 1 (Real.log (16*L/(φ*Real.log 2)))
  have κ1 : 1≤κ := le_max_left _ _
  have κexp : Real.exp (-κ)≤φ*Real.log 2/(16*L) := by
    have arg : 0<16*L/(φ*Real.log 2) := by positivity
    have le : Real.log (16*L/(φ*Real.log 2))≤κ := le_max_right _ _
    have mono : Real.exp (-κ)≤Real.exp (-Real.log (16*L/(φ*Real.log 2))) :=
      Real.exp_le_exp.mpr (by linarith only [le])
    have value : Real.exp (-Real.log (16*L/(φ*Real.log 2)))=φ*Real.log 2/(16*L) := by
      rw [Real.exp_neg,Real.exp_log arg,inv_div]
    rw [value] at mono
    exact mono
  let c : ℝ := φ/(2*κ)
  have cp : 0<c := by dsimp only [c]; positivity
  let C : ℝ := max C₁ 0+C₂+c*κ
  have Cn : 0≤C := by
    have : 0≤ max C₁ 0 := le_max_right _ _
    have : 0≤c*κ := by positivity
    dsimp only [C]
    linarith
  refine ⟨c,C,cp,Cn,?_⟩
  intro X
  have sumNonneg : 0≤logSum q a X := by
    unfold logSum
    apply sum_nonneg
    intro p _
    split_ifs with h
    · exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
    · exact le_rfl
  by_cases small : Real.log X<κ
  · have : c*Real.log X≤c*κ := mul_le_mul_of_nonneg_left small.le cp.le
    have m0 : 0≤ max C₁ 0 := le_max_right _ _
    dsimp only [C]
    linarith only [this,sumNonneg,C₂n,m0]
  have big : κ≤Real.log X := not_lt.mp small
  have logpos : 0<Real.log X := by linarith only [big,κ1]
  have xp : 0<X := by
    rcases X.eq_zero_or_pos with rfl | h
    · simp at logpos
    · exact h
  have xr : (0:ℝ)<X := by exact_mod_cast xp
  let x : ℝ := 1+κ/Real.log X
  have x1 : 1<x := by
    have : 0<κ/Real.log X := by positivity
    dsimp only [x]
    linarith only [this]
  have x2 : x≤2 := by
    have : κ/Real.log X≤1 := (div_le_one logpos).mpr big
    dsimp only [x]
    linarith only [this]
  have series := lower (x:=x) ⟨x1,x2⟩
  have summable : Summable (fun n : ℕ=>residueClass a n/(n:ℝ)^x) :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt
        (by exact_mod_cast x1))
  have split := summable.sum_add_tsum_nat_add (X+1)
  have head := headBound a X x1.le
  have tailTerm (k : ℕ) : residueClass a (k+(X+1))/((k+(X+1):ℕ):ℝ)^x
      ≤vonMangoldt (k+(X+1))/((k+(X+1):ℕ):ℝ)^x :=
    div_le_div_of_nonneg_right (ArithmeticFunction.vonMangoldt.residueClass_le a _)
      (Real.rpow_nonneg (Nat.cast_nonneg _) x)
  have tail : (∑'k : ℕ,residueClass a (k+(X+1))/((k+(X+1):ℕ):ℝ)^x)
      ≤2*L*(X:ℝ)^(1-x)/(1-(2:ℝ)^(1-x)) := by
    apply Real.tsum_le_of_sum_range_le
    · intro k
      exact div_nonneg (ArithmeticFunction.vonMangoldt.residueClass_nonneg a _)
        (Real.rpow_nonneg (Nat.cast_nonneg _) x)
    · intro m
      exact (sum_le_sum (fun k _=>tailTerm k)).trans (tailBound xp x1 m)
  -- the size of the tail
  have power : (X:ℝ)^(1-x)=Real.exp (-κ) := by
    rw [Real.rpow_def_of_pos xr]
    congr 1
    dsimp only [x]
    field_simp
    ring
  let u : ℝ := κ*Real.log 2/Real.log X
  have up : 0<u := by dsimp only [u]; positivity
  have u1 : u≤1 := by
    have l2le : Real.log 2≤1 := by
      have := Real.log_two_lt_d9
      linarith only [this]
    dsimp only [u]
    rw [div_le_one logpos]
    nlinarith only [big,l2le,κ1,l2]
  have two : (2:ℝ)^(1-x)=Real.exp (-u) := by
    rw [Real.rpow_def_of_pos (by norm_num)]
    congr 1
    dsimp only [x,u]
    field_simp
    ring
  have gap : u/2≤1-(2:ℝ)^(1-x) := by
    rw [two,Real.exp_neg]
    have e1 : 1+u≤Real.exp u := by
      have := Real.add_one_le_exp u
      linarith only [this]
    have inv : (Real.exp u)⁻¹≤(1+u)⁻¹ := inv_anti₀ (by linarith only [up]) e1
    have val : (1+u)⁻¹≤1-u/2 := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [up])]
      nlinarith only [up,u1]
    linarith only [inv,val]
  have tailSize : 2*L*(X:ℝ)^(1-x)/(1-(2:ℝ)^(1-x))≤φ/(4*κ)*Real.log X := by
    have den : 0<1-(2:ℝ)^(1-x) := by linarith only [gap,up]
    rw [div_le_iff₀ den,power]
    have e0 := Real.exp_pos (-κ)
    have κp : 0<κ := by linarith only [κ1]
    have step1 : 2*L*Real.exp (-κ)≤2*L*(φ*Real.log 2/(16*L)) :=
      mul_le_mul_of_nonneg_left κexp (by positivity)
    have value : 2*L*(φ*Real.log 2/(16*L))=φ*Real.log 2/8 := by
      field_simp
      ring
    have rhs : φ/(4*κ)*Real.log X*(u/2)=φ*Real.log 2/8 := by
      dsimp only [u]
      field_simp
      ring
    have mono : φ/(4*κ)*Real.log X*(u/2)≤φ/(4*κ)*Real.log X*(1-(2:ℝ)^(1-x)) :=
      mul_le_mul_of_nonneg_left gap (by positivity)
    linarith only [step1,value,rhs,mono]
  have main : φ/(x-1)=φ/κ*Real.log X := by
    have xm : x-1=κ/Real.log X := by
      dsimp only [x]
      ring
    rw [xm,div_div_eq_mul_div,mul_div_right_comm]
  have m0 : C₁≤ max C₁ 0 := le_max_left _ _
  have cval : c*Real.log X=φ/(2*κ)*Real.log X := rfl
  have e4 : 4*(φ/(4*κ))=φ/κ := by
    rw [←mul_div_assoc,mul_div_mul_left _ _ (by norm_num : (4:ℝ)≠0)]
  have e2 : 2*(φ/(4*κ))=φ/(2*κ) := by
    rw [←mul_div_assoc,show (4:ℝ)*κ=2*(2*κ) by ring,
      mul_div_mul_left _ _ (by norm_num : (2:ℝ)≠0)]
  have half : φ/κ*Real.log X-φ/(4*κ)*Real.log X=3*(φ/(4*κ)*Real.log X) := by
    rw [←e4]
    ring
  have quarter : φ/(2*κ)*Real.log X=2*(φ/(4*κ)*Real.log X) := by
    rw [←e2]
    ring
  have pos : 0≤φ/(4*κ)*Real.log X := by
    have κp : 0<κ := by linarith only [κ1]
    positivity
  have ck : 0≤c*κ := by
    have κp : 0<κ := by linarith only [κ1]
    positivity
  change φ/(x-1)-C₁≤_ at series
  dsimp only [C]
  linarith only [series,split,head,tail,tailSize,main,m0,cval,half,quarter,pos,ck]

#print axioms logSum_lower
end Erdos1052.APMertens
