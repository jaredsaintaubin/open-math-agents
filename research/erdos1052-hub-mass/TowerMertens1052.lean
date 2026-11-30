import APMertens1052
import PrimeSieveLog1052

/-! The reciprocal sum of the primes congruent to 1 modulo `m` grows along a tower.

There are `M` and `X₀` such that each interval `(X, X ^ M]` with `X ≥ X₀` has primes
`ℓ ≡ 1 (mod m)` with reciprocal sum at least `1 / M`. Thus the primes of the class up to
`X₀ ^ (M ^ k)` have reciprocal sum at least `k / M`. -/
namespace Erdos1052.APMertens
open Finset
open Erdos1052.PrimeSieve (primeLogMoment)

/-- The primes up to `y` that are congruent to 1 modulo `m`. -/
noncomputable def classPrimes (m y : ℕ) : Finset ℕ := by
  classical
  exact (Nat.primesLE y).filter (fun ℓ=>(ℓ:ZMod m)=1)

theorem mem_classPrimes {m y ℓ : ℕ} :
    ℓ∈classPrimes m y ↔ ℓ≤y ∧ ℓ.Prime ∧ (ℓ:ZMod m)=1 := by
  classical
  unfold classPrimes
  rw [mem_filter,Nat.mem_primesLE,and_assoc]

theorem classPrimes_mono (m : ℕ) {x y : ℕ} (le : x≤y) : classPrimes m x⊆classPrimes m y := by
  intro ℓ hℓ
  obtain ⟨a,b,c⟩ := mem_classPrimes.mp hℓ
  exact mem_classPrimes.mpr ⟨a.trans le,b,c⟩

theorem logSum_eq (m X : ℕ) :
    logSum m 1 X=∑ℓ∈classPrimes m X,Real.log ℓ/(ℓ:ℝ) := by
  classical
  unfold logSum
  rw [←sum_filter]
  apply sum_congr _ (fun _ _=>rfl)
  ext ℓ
  rw [mem_filter,mem_range,mem_classPrimes]
  constructor
  · rintro ⟨lt,pr,cls⟩
    exact ⟨Nat.lt_succ_iff.mp lt,pr,cls⟩
  · rintro ⟨le,pr,cls⟩
    exact ⟨Nat.lt_succ_of_le le,pr,cls⟩

/-- The reciprocal sum of the primes of the class in one tower interval. -/
theorem towerStep (m : ℕ) [NeZero m] : ∃M X₀ : ℕ,2≤M ∧ 2≤X₀ ∧ ∀X : ℕ,X₀≤X →
    (M:ℝ)⁻¹≤∑ℓ∈classPrimes m (X^M)\classPrimes m X,(ℓ:ℝ)⁻¹ := by
  classical
  obtain ⟨c,C,cp,Cn,lower⟩ := logSum_lower (q:=m) (a:=1) isUnit_one
  let M := ⌈4/c⌉₊+2
  let X₀ := ⌈Real.exp (C+1)⌉₊+2
  have Mc : 4≤c*(M:ℝ) := by
    have ceil := Nat.le_ceil (4/c)
    have cast : (M:ℝ)=(⌈4/c⌉₊:ℝ)+2 := by
      dsimp only [M]
      push_cast
      rfl
    have step := (div_le_iff₀ cp).mp ceil
    rw [cast]
    nlinarith only [step,cp]
  refine ⟨M,X₀,by dsimp only [M]; omega,by dsimp only [X₀]; omega,?_⟩
  intro X hX
  have x2 : 2≤X := (show 2≤X₀ by dsimp only [X₀]; omega).trans hX
  have xp : 0<X := by omega
  have xr : (0:ℝ)<X := by exact_mod_cast xp
  have logX : C+1≤Real.log X := by
    have ceil := Nat.le_ceil (Real.exp (C+1))
    have big : Real.exp (C+1)≤X := by
      have cast : ((⌈Real.exp (C+1)⌉₊:ℕ):ℝ)≤(X:ℝ) := by
        exact_mod_cast (show ⌈Real.exp (C+1)⌉₊≤X by dsimp only [X₀] at hX; omega)
      linarith only [ceil,cast]
    have := Real.log_le_log (Real.exp_pos _) big
    rwa [Real.log_exp] at this
  have lpos : 0<Real.log X := by linarith only [logX,Cn]
  have mp : 0<M := by dsimp only [M]; omega
  have mr : (0:ℝ)<M := by exact_mod_cast mp
  let A := classPrimes m X
  let B := classPrimes m (X^M)
  have ab : A⊆B := classPrimes_mono m (Nat.le_self_pow mp.ne' X)
  have top := lower (X^M)
  rw [logSum_eq] at top
  push_cast at top
  rw [Real.log_pow] at top
  have bottom := primeLogMoment xp A (fun q hq=>
    ⟨(mem_classPrimes.mp hq).2.1,(mem_classPrimes.mp hq).1⟩)
  have split : (∑ℓ∈B\A,Real.log ℓ/(ℓ:ℝ))+(∑ℓ∈A,Real.log ℓ/(ℓ:ℝ))=∑ℓ∈B,Real.log ℓ/(ℓ:ℝ) :=
    sum_sdiff ab
  have each : ∀ℓ∈B\A,Real.log ℓ/(ℓ:ℝ)≤(M:ℝ)*Real.log X*(ℓ:ℝ)⁻¹ := by
    intro ℓ hℓ
    obtain ⟨le,pr,_⟩ := mem_classPrimes.mp (mem_sdiff.mp hℓ).1
    have lr : (0:ℝ)<ℓ := by exact_mod_cast pr.pos
    have cast : (ℓ:ℝ)≤((X^M:ℕ):ℝ) := by exact_mod_cast le
    have lg := Real.log_le_log lr cast
    push_cast at lg
    rw [Real.log_pow] at lg
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_right lg (inv_nonneg.mpr lr.le)
  have total := sum_le_sum each
  rw [←mul_sum] at total
  have key : Real.log X≤(M:ℝ)*Real.log X*∑ℓ∈B\A,(ℓ:ℝ)⁻¹ := by
    have gain : 4*Real.log X≤c*((M:ℝ)*Real.log X) := by nlinarith only [Mc,lpos]
    linarith only [total,split,top,bottom,gain,logX]
  have pos : 0<(M:ℝ)*Real.log X := by positivity
  rw [inv_eq_one_div,div_le_iff₀ mr]
  have scaled : Real.log X*1≤Real.log X*((∑ℓ∈B\A,(ℓ:ℝ)⁻¹)*(M:ℝ)) := by
    linarith only [key]
  exact le_of_mul_le_mul_left scaled lpos

/-- **The tower bound.** The primes congruent to 1 modulo `m` up to `X₀ ^ (M ^ k)` have
reciprocal sum at least `k / M`. -/
theorem tower (m : ℕ) [NeZero m] : ∃M X₀ : ℕ,2≤M ∧ 2≤X₀ ∧ ∀k y : ℕ,X₀^(M^k)≤y →
    (k:ℝ)/(M:ℝ)≤∑ℓ∈classPrimes m y,(ℓ:ℝ)⁻¹ := by
  classical
  obtain ⟨M,X₀,m2,x2,step⟩ := towerStep m
  refine ⟨M,X₀,m2,x2,?_⟩
  have base : ∀k : ℕ,(k:ℝ)/(M:ℝ)≤∑ℓ∈classPrimes m (X₀^(M^k)),(ℓ:ℝ)⁻¹ := by
    intro k
    induction k with
    | zero =>
      simp only [Nat.cast_zero,zero_div]
      exact sum_nonneg (fun ℓ _=>by positivity)
    | succ k ih =>
      let X := X₀^(M^k)
      have big : X₀≤X := Nat.le_self_pow (by positivity) X₀
      have next : X₀^(M^(k+1))=X^M := by
        dsimp only [X]
        rw [←pow_mul,pow_succ]
      have sub := classPrimes_mono m (Nat.le_self_pow (by omega : M≠0) X)
      have gain := step X big
      rw [next,←sum_sdiff sub]
      push_cast
      rw [add_div,add_comm]
      have one : (1:ℝ)/(M:ℝ)=(M:ℝ)⁻¹ := one_div _
      rw [one]
      exact add_le_add gain ih
  intro k y le
  exact (base k).trans (sum_le_sum_of_subset_of_nonneg (classPrimes_mono m le)
    (fun ℓ _ _=>by positivity))

#print axioms tower
end Erdos1052.APMertens
