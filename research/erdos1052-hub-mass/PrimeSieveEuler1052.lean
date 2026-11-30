import PrimeSieveSurvivors1052
import FableSieveTail1052

/-! Uniform comparison of the truncated sieve factors with the required
Euler product over every forbidden prime. -/
namespace Erdos1052.PrimeSieve
open Finset FableSieveTail1052

noncomputable def freePart (q : ℕ) : ℝ := 1-(q:ℝ)⁻¹
noncomputable def density (P : Finset ℕ) := ∏q∈P,freePart q

theorem freePos {q : ℕ} (qp : q.Prime) : 0<freePart q :=
  sub_pos.mpr ((inv_lt_one₀ (Nat.cast_pos.mpr qp.pos)).mpr (by exact_mod_cast qp.one_lt))

theorem densityPos (P : Finset ℕ) (pr : ∀q∈P,q.Prime) : 0<density P :=
  prod_pos (fun q hq=>freePos (pr q hq))

theorem localCompare (j : ℕ) (Q : Finset ℕ) :
    let P := smallPrimes j
    1 ≤ (∏q∈P,(1+odds Q q))*density P*density (Q∩P) := by
  classical
  let P := smallPrimes j
  have point (q : ℕ) (hq : q∈P) :
      1≤(1+odds Q q)*freePart q*(if q∈Q then freePart q else 1) := by
    have hp := (smallData hq).2.1
    have qr : (5:ℝ)≤q := by exact_mod_cast hp
    have qp : 0<(q:ℝ) := by linarith
    have ne : 0≠q-1 := by omega
    by_cases mem : q∈Q
    · simp [mem,odds,badResidues,ne,freePart]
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

theorem largePrimeCost {j : ℕ} (Q : Finset ℕ)
    (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q^4≤2^j) :
    let T := Q\smallPrimes j
    (∑q∈T,(q:ℝ)⁻¹)≤257 := by
  let b := sieveIndex j
  let z := 2^b
  let T := Q\smallPrimes j
  have bp : 0<b := Nat.succ_pos _
  have logz : Real.log (z:ℝ)=(b:ℝ)*Real.log 2 := by
    change Real.log (((2:ℕ)^b:ℕ):ℝ)=_
    rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow]
  have lpos := Real.log_pos (by norm_num : (1:ℝ)<2)
  have lz : 0<Real.log (z:ℝ) := logz ▸ mul_pos (Nat.cast_pos.mpr bp) lpos
  have each (q : ℕ) (hq : q∈T) :
      (q:ℝ)⁻¹*Real.log z ≤ Real.log q/(q:ℝ)+(if q=3 then Real.log z else 0) := by
    obtain ⟨qm,out⟩ := mem_sdiff.mp hq
    obtain ⟨qp,q2,_⟩ := pr q qm
    have lp := Real.log_nonneg (by exact_mod_cast qp.one_le : 1≤(q:ℝ))
    by_cases three : q=3
    · subst q
      norm_num only [Nat.cast_ofNat, if_true] at lp ⊢
      have iv : (3:ℝ)⁻¹≤1 := by norm_num
      nlinarith [mul_le_mul_of_nonneg_right iv lz.le]
    · have zl : z < q := by
        by_contra! le
        exact out (mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨le,qp⟩,by simp [q2,three]⟩)
      have lg := Real.log_le_log (by exact_mod_cast (pow_pos (by decide : 0<2) b) : 0<(z:ℝ))
        (by exact_mod_cast zl.le : (z:ℝ)≤q)
      simpa only [if_neg three,add_zero,div_eq_mul_inv,mul_comm (q:ℝ)⁻¹] using
        mul_le_mul_of_nonneg_right lg (inv_nonneg.mpr (Nat.cast_nonneg q))
  have le := sum_le_sum each
  rw [←sum_mul,sum_add_distrib] at le
  have sing : (∑q∈T,if q=3 then Real.log z else 0)≤Real.log z := by
    by_cases mem : 3∈T <;> simp [mem,lz.le]
  have h := primeLogMoment (by positivity : 0<(2:ℕ)^j) T (fun q hq=>by
    obtain ⟨qp,_,sz⟩ := pr q (mem_sdiff.mp hq).1
    exact ⟨qp,(by simpa using Nat.pow_le_pow_right qp.pos (show 1≤4 by decide) : q≤q^4).trans sz⟩)
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  have jj : j≤128*b := by dsimp [b,sieveIndex]; omega
  have diff := mul_le_mul_of_nonneg_right (show (j:ℝ)≤128*b by exact_mod_cast jj) lpos.le
  apply le_of_mul_le_mul_right (a:=Real.log (z:ℝ)) _ lz
  rw [logz] at le sing ⊢
  linarith only [le,sing,h,diff]

theorem tailCorrection {j : ℕ} (Q : Finset ℕ) (pr : ∀q∈Q,q.Prime ∧ q≠2 ∧ q^4≤2^j) :
    1≤Real.exp 258*density (Q\smallPrimes j) := by
  let T := Q\smallPrimes j
  have primes := fun q (hq : q∈T)=>(pr q (mem_sdiff.mp hq).1).1
  have pos := densityPos T primes
  have cap := eulerExpCap T primes
  have hm := largePrimeCost Q pr
  change (∑q∈T,(q:ℝ)⁻¹)≤257 at hm
  change (∏q∈T,(freePart q)⁻¹) ≤ Real.exp (1+∑q∈T,(q:ℝ)⁻¹) at cap
  rw [prod_inv_distrib] at cap
  change (density T)⁻¹ ≤ _ at cap
  have le := cap.trans (Real.exp_le_exp.mpr (by linarith only [hm] : 1+∑q∈T,(q:ℝ)⁻¹≤258))
  exact (inv_le_iff_one_le_mul₀ pos).mp le

#print axioms localCompare
#print axioms tailCorrection
end Erdos1052.PrimeSieve
