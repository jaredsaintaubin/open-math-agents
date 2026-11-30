import PolylogRepeatedPrime1052

/-! A local bound on the mass of repeated primes controls the simple-prime
reciprocal sum below a corresponding finite window. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052 Erdos1052.PrimeSieve FableSaturatedSupply1052

def localRepeats (n y : ℕ) := (repeats n).filter (fun q=>q≤y)
noncomputable def localMass (n y : ℕ) := ∑q∈localRepeats n y,(q:ℝ)⁻¹

theorem localMass_mono {x y : ℕ} (n : ℕ) (le : x≤y) : localMass n x≤localMass n y := by
  have sub : localRepeats n x⊆localRepeats n y := fun _ hp=>
    mem_filter.mpr ⟨(mem_filter.mp hp).1,((mem_filter.mp hp).2).trans le⟩
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)

private theorem innerWithin {p y : ℕ} (yp : 2≤y) (cut : p<2*y^4) :
    2^(p.log2/4).sqrt≤y := by
  let u := y.log2
  have y0 : y≠0 := by omega
  have u1 : 1≤u := (Nat.le_log2 y0).mpr yp
  have yp' : y≤2^(u+1) := (Nat.lt_log2_self (n:=y)).le
  have upper := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left yp' 4)
  have power : 2*((2^(u+1))^4)=2^(4*(u+1)+1) := by
    rw [←pow_mul,pow_succ,Nat.mul_comm (u+1) 4,Nat.mul_comm]
  rw [power] at upper
  by_cases pn : p=0
  · subst p; simpa using (show 1≤y by omega)
  have jlt := (Nat.log2_lt pn).mpr (cut.trans_le upper)
  have root : (p.log2/4).sqrt≤u := by
    by_contra! gt
    have sq := Nat.le_sqrt.mp (show u+1≤(p.log2/4).sqrt by omega)
    have le : p.log2/4≤u+1 := by omega
    nlinarith
  exact (Nat.pow_le_pow_right (by decide : 0<2) root).trans (Nat.log2_self_le y0)

theorem lowWindowTail (H : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀n y : ℕ,Erdos1052.IsUnitaryPerfect n → 2≤y → localMass n y≤H →
      ∀W : Finset ℕ,W⊆simples n → (∀p∈W,A<p ∧ p<2*y^4) → mass W≤ε := by
  obtain ⟨J₁,big⟩ := large_eventually 1
  obtain ⟨J₂,wnd⟩ := TallSmoothMass.sqrtWindowEventually H 1
  obtain ⟨A,tail⟩ := FableSieveTail1052.unsaturatedTail (by dsimp [upperConstant]; positivity) sieveUpper ep
  let J := max J₁ J₂
  refine ⟨max A (2^J),?_⟩
  intro n y hn yp hmass W ws bounds
  apply tail n hn W ws
  intro p hp
  obtain ⟨large,upper⟩ := bounds p hp
  have lt : 2^J<p := (le_max_right ..).trans_lt large
  have pj : J≤p.log2 := (Nat.le_log2 (by omega)).mpr lt.le
  have j1 := (le_max_left J₁ J₂).trans pj
  have j2 := (le_max_right J₁ J₂).trans pj
  obtain ⟨_,vw,_,grow⟩ := wnd p.log2 j2
  have small := innerWithin yp upper
  refine ⟨(le_max_left ..).trans_lt large,
    FableSieveTail1052.unsaturated_of_window (localRepeats n y) hmass ?_ ?_ grow⟩
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro q qp q2 qy out
    by_contra! tall
    have inc : q∈tallSet n p.log2 := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨qy.trans (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_self _)),qp⟩,q2,tall⟩
    have rep := (tall_source hn (show 1≤1 by decide) (big _ j1) inc).1
    exact out (mem_filter.mpr ⟨rep,qy.trans small⟩)


private theorem largeTail {H : ℝ} {n d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (dp : 0<d) :
    let a := n.factorization 2
    let J := d+(a+2).log2+1
    let y := (J+2)^d
    localMass n y≤H → ∀W : Finset ℕ,W⊆simples n → (∀p∈W,2*y^4≤p) →
      mass W≤(2+3*upperConstant*Real.exp (2+H))/(d:ℝ) := by
  intro a J y bound W ws high
  have yp : 0<y := Nat.pow_pos (by dsimp [J]; omega)
  have jp : 0<J := by dsimp [J]; omega
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have ap : (0:ℝ)<(a:ℝ)+2 := by positivity
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  let E := localRepeats n y
  have cap := cutoffCapacity E (fun q qr qy=>mem_filter.mpr ⟨qr,qy⟩)
  have pay := highWindow (J:=J) hn yp W E ws high cap
  have mid := mul_le_mul_of_nonneg_left (densityLogExcept jp dp E bound) cp
  change upperConstant*(densityTo y E*(1+Real.log J))≤upperConstant*(3*Real.exp (2+H)/d) at mid
  have dy : d≤y := (two_power_ge d).trans (Nat.pow_le_pow_left (by omega : 2≤J+2) d)
  have ys : (y:ℝ)⁻¹≤(d:ℝ)⁻¹ := inv_anti₀ dr (by exact_mod_cast dy)
  have huge : (d:ℝ)*((a:ℝ)+2)≤(2:ℝ)^J := num_le_power a d
  have ec : ((a:ℝ)+2)*((2:ℝ)^J)⁻¹≤(d:ℝ)⁻¹ := by
    rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) dr]
    linarith only [huge]
  change mass W≤(y:ℝ)⁻¹+upperConstant*densityTo y E*(1+Real.log J)+((a:ℝ)+2)*((2:ℝ)^J)⁻¹ at pay
  rw [div_eq_mul_inv] at mid ⊢
  linarith only [pay,ys,mid,ec]

theorem simpleTailOfLocal (H : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∃K A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
      localMass n (((n.factorization 2+2).log2+2)^K)≤H →
      ∀W : Finset ℕ,W⊆simples n → (∀p∈W,A<p) → mass W≤ε := by
  let C := 2+3*upperConstant*Real.exp (2+H)
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have pos : 0<C := by dsimp [C]; positivity
  obtain ⟨d,big⟩ := exists_nat_gt (C/(ε/2)+2)
  have ep2 : 0<ε/2 := half_pos ep
  have dc : 2<(d:ℝ) := by linarith only [big,div_pos pos ep2]
  have dp : 0<d := by exact_mod_cast (show (0:ℝ)<d by linarith)
  have room : C/(d:ℝ)≤ε/2 := by
    have pay := (div_lt_iff₀ ep2).mp (by linarith : C/(ε/2)<d)
    apply (div_le_iff₀ (by exact_mod_cast dp)).mpr
    linarith only [pay]
  obtain ⟨A,low⟩ := lowWindowTail H ep2
  refine ⟨(d+2)*d*4+1,A,?_⟩
  intro n hn bound W ws far
  let a := n.factorization 2
  let J := d+(a+2).log2+1
  let y := (J+2)^d
  have yp : 0<y := Nat.pow_pos (by dsimp [J]; omega)
  have dy : d≤y := (two_power_ge d).trans (Nat.pow_le_pow_left (by dsimp [J]; omega : 2≤J+2) d)
  have y2 : 2≤y := (show 2≤d by exact_mod_cast dc.le).trans dy
  have yy : y≤2*y^4 := by have := Nat.le_self_pow (by decide : 4≠0) y; omega
  have budget := (localMass_mono n (yy.trans (scaleUpper a d))).trans bound
  let U := W.filter (fun p=>p<2*y^4)
  let V := W.filter (fun p=>¬p<2*y^4)
  have lo := low n y hn y2 budget U ((filter_subset ..).trans ws) (fun p hp=>
    ⟨far p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hi := largeTail hn dp budget V ((filter_subset ..).trans ws) (fun p hp=>Nat.le_of_not_gt (mem_filter.mp hp).2)
  have cut : mass U+mass V=mass W := sum_filter_add_sum_filter_not W _ _
  linarith only [lo,cut,hi.trans room]

#print axioms lowWindowTail
#print axioms simpleTailOfLocal
end Erdos1052.RepeatedMassSieve.HubGap

