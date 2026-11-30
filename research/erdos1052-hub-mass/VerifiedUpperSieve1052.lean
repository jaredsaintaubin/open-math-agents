import PrimeSieveEuler1052
import SaturatedPowerBridge1052

/-! A uniform upper-bound sieve for primes in a dyadic interval avoiding
the residues -1 at a prescribed set of odd primes. -/
namespace Erdos1052.PrimeSieve
open Finset FableSieveTail1052

noncomputable def upperConstant : ℝ := 256*(2*(2+2^64))*Real.exp 3*Real.exp 258

theorem sieveUpper : SieveUpper upperConstant := by
  classical
  intro j Q W pr avoid
  let b := sieveIndex j
  let z := 2^b
  let P := smallPrimes j
  let I := Q∩P
  let T := Q\P
  let B := ∏q∈P,(1+odds Q q)
  let D : ℝ := 2*(2+2^64)
  let X : ℝ := 2^j
  have ws := survivors j Q W avoid
  change (W.card:ℝ)*B≤D*X at ws
  have loc := localCompare j Q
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

open TallSmoothMass FableSaturatedSupply1052 in
theorem publicH2_of_matching_and_bounded {K a h : ℕ} (kp : 1≤K) (ap : 0<a)
    (matching : MatchingBound K) (bounded : BoundedRemaining a h) :
    OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R1_H1_R3.H2 :=
  publicH2_of_boundedRemaining kp ap (by dsimp [upperConstant]; positivity)
    sieveUpper matching bounded

#print axioms sieveUpper
#print axioms publicH2_of_matching_and_bounded
end Erdos1052.PrimeSieve
