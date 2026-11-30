import LogWindowFiniteness1052

/-! Only the small odd primes with unusually high exponents need to enter the
local reciprocal sum. Both the valuation threshold and the permitted sum are free. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052 Erdos1052.PrimeSieve FableSaturatedSupply1052

def exceptional (n y b : ℕ) := (localRepeats n y).filter (fun q=>q^b<n.factorization q)
noncomputable def exceptionalMass (n y b : ℕ) := ∑q∈exceptional n y b,(q:ℝ)⁻¹

theorem exceptional_mono {x y : ℕ} (n b : ℕ) (le : x≤y) : exceptionalMass n x b≤exceptionalMass n y b := by
  have sub : exceptional n x b⊆exceptional n y b := by
    intro q hg
    obtain ⟨mem,big⟩ := mem_filter.mp hg
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp mem).1,((mem_filter.mp mem).2).trans le⟩,big⟩
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)

private theorem innerPower {p y b : ℕ} (yp : 2≤y) (enough : b+4≤y.log2)
    (cut : p<2*y^(b+4)) : 2^(p.log2/4).sqrt≤y := by
  let u := y.log2
  have y0 : y≠0 := by omega
  have yp' : y≤2^(u+1) := (Nat.lt_log2_self (n:=y)).le
  have upper := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left yp' (b+4))
  have power : 2*((2^(u+1))^(b+4))=2^((b+4)*(u+1)+1) := by
    rw [←pow_mul,pow_succ,Nat.mul_comm (u+1) (b+4),Nat.mul_comm]
  rw [power] at upper
  by_cases pn : p=0
  · subst p; simpa using (show 1≤y by omega)
  have jlt := (Nat.log2_lt pn).mpr (cut.trans_le upper)
  have cap := Nat.mul_le_mul_right (u+1) enough
  have root : (p.log2/4).sqrt≤u := by
    by_contra! high
    have sq := Nat.le_sqrt.mp (show u+1≤(p.log2/4).sqrt by omega)
    change (b+4)*(u+1)≤u*(u+1) at cap
    have jj : p.log2/4≤u*(u+1) := by omega
    nlinarith
  exact (Nat.pow_le_pow_right (by decide : 0<2) root).trans (Nat.log2_self_le y0)

private theorem lowExceptionalTail (b : ℕ) (H : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∃A : ℕ,∀n y : ℕ,Erdos1052.IsUnitaryPerfect n → 2≤y → b+4≤y.log2 → exceptionalMass n y b≤H →
      ∀W : Finset ℕ,W⊆simples n → (∀p∈W,A<p ∧ p<2*y^(b+4)) → mass W≤ε := by
  obtain ⟨J₁,big⟩ := large_eventually 1
  obtain ⟨J₂,wnd⟩ := TallSmoothMass.sqrtWindowEventually H b
  obtain ⟨A,tail⟩ := FableSieveTail1052.unsaturatedTail (by dsimp [upperConstant]; positivity) sieveUpper ep
  let J := max J₁ J₂
  refine ⟨max A (2^J),?_⟩
  intro n y hn yp wide hmass W ws bounds
  apply tail n hn W ws
  intro p hp
  obtain ⟨large,upper⟩ := bounds p hp
  have lt : 2^J<p := (le_max_right ..).trans_lt large
  have pj : J≤p.log2 := (Nat.le_log2 (by omega)).mpr lt.le
  have j1 := (le_max_left J₁ J₂).trans pj
  have j2 := (le_max_right J₁ J₂).trans pj
  obtain ⟨wp,vw,amplify,grow⟩ := wnd p.log2 j2
  have small := innerPower yp wide upper
  refine ⟨(le_max_left ..).trans_lt large,
    FableSieveTail1052.unsaturated_of_window (exceptional n y b) hmass ?_ ?_ grow⟩
  · rw [←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · intro q qp q2 qy out
    by_contra! tall
    have inc : q∈tallSet n p.log2 := mem_filter.mpr ⟨Nat.mem_primesLE.mpr
      ⟨qy.trans (Nat.pow_le_pow_right (by decide) (Nat.sqrt_le_self _)),qp⟩,q2,tall⟩
    have rep := (tall_source hn (show 1≤1 by decide) (big _ j1) inc).1
    let w := p.log2/4
    let v := w.sqrt
    have room : v*b≤w := by
      have div : b*(v+1)≤w := (Nat.le_div_iff_mul_le (Nat.succ_pos v)).mp amplify
      nlinarith only [div]
    have power : q^b≤2^w := by
      calc
        q^b ≤ (2^v)^b := Nat.pow_le_pow_left qy b
        _ = 2^(v*b) := (pow_mul ..).symm
        _ ≤ 2^w := Nat.pow_le_pow_right (by decide) room
    have lower := (floor_window (by decide : 1≤1) (big _ j1) wp).trans (tall_floor inc)
    have nz : 0<2^w := by positivity
    change 32*2^w≤n.factorization q at lower
    exact out (mem_filter.mpr ⟨mem_filter.mpr ⟨rep,qy.trans small⟩,by omega⟩)


private theorem highExceptionalCount {H : ℝ} {n d b : ℕ} (M : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (dp : 0<d) :
    let a := M
    let J := d+(a+2).log2+1
    let y := (J+2)^d
    exceptionalMass n y b≤H → ∀W : Finset ℕ,W⊆simples n → W.card≤M+2 → (∀p∈W,2*y^(b+4)≤p) →
      mass W≤(2+3*upperConstant*Real.exp (2+H))/(d:ℝ) := by
  intro a J y bound W ws count high
  have yp : 0<y := Nat.pow_pos (by dsimp [J]; omega)
  have jp : 0<J := by dsimp [J]; omega
  have dr : (0:ℝ)<d := by exact_mod_cast dp
  have ap : (0:ℝ)<(a:ℝ)+2 := by positivity
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  let E := exceptional n y b
  let Q := primesThrough y E
  have data {q : ℕ} (hq : q∈Q) : q.Prime ∧ q≠2 ∧ q≤y ∧ q∉E := by
    obtain ⟨m,no⟩ := mem_sdiff.mp hq
    obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp m
    exact ⟨pr,fun eq=>no (mem_insert.mpr (Or.inl eq)),le,fun he=>no (mem_insert_of_mem he)⟩
  have capped (q : ℕ) (hq : q∈Q) : n.factorization q≤q^b := by
    by_contra! tall
    have one : 1≤q^b := Nat.pow_pos (data hq).1.pos
    have mem : q∈repeats n := mem_repeats.mpr ⟨by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega,(data hq).2.1,by omega⟩
    exact (data hq).2.2.2 (mem_filter.mpr ⟨mem_filter.mpr ⟨mem,(data hq).2.2.1⟩,tall⟩)
  have cnt : Q.card≤y := by
    have sub : Q⊆Icc 1 y := fun q hq=>mem_Icc.mpr ⟨(data hq).1.one_le,(data hq).2.2.1⟩
    simpa using card_le_card sub
  have sumcap : (∑q∈Q,n.factorization q)≤y^(b+1) := by
    have sm := sum_le_sum (fun q hq=>(capped q hq).trans (Nat.pow_le_pow_left (data hq).2.2.1 b))
    calc
      _ ≤ Q.card*y^b := by simpa using sm
      _ ≤ y*y^b := Nat.mul_le_mul_right _ cnt
      _ = _ := by rw [pow_succ,Nat.mul_comm]
  have pow4 := Nat.pow_le_pow_right yp (show 4≤b+4 by omega)
  have pow2 := Nat.pow_le_pow_right yp (show b+2≤b+4 by omega)
  have pay := windowByCount (J:=J) hn yp W E ws
    (fun p hp=>(Nat.mul_le_mul_left 2 pow4).trans (high p hp)) (pow_pos yp (b+1)) (fun p hp=>by
      have deep := high p hp
      rw [show y*y^(b+1)=y^(b+2) by rw [pow_succ y (b+1),Nat.mul_comm]]
      omega) sumcap
  have mid := mul_le_mul_of_nonneg_left (densityLogExcept jp dp E bound) cp
  change upperConstant*(densityTo y E*(1+Real.log J))≤upperConstant*(3*Real.exp (2+H)/d) at mid
  have dy : d≤y := (two_power_ge d).trans (Nat.pow_le_pow_left (by omega : 2≤J+2) d)
  have ys : (y:ℝ)⁻¹≤(d:ℝ)⁻¹ := inv_anti₀ dr (by exact_mod_cast dy)
  have huge : (d:ℝ)*((a:ℝ)+2)≤(2:ℝ)^J := num_le_power a d
  have ec : ((a:ℝ)+2)*((2:ℝ)^J)⁻¹≤(d:ℝ)⁻¹ := by
    rw [←div_eq_mul_inv,inv_eq_one_div,div_le_div_iff₀ (by positivity) dr]
    linarith only [huge]
  change mass W≤(y:ℝ)⁻¹+upperConstant*densityTo y E*(1+Real.log J)+(W.card:ℝ)*((2:ℝ)^J)⁻¹ at pay
  have compare := mul_le_mul_of_nonneg_right (show (W.card:ℝ)≤(a:ℝ)+2 by exact_mod_cast count) (by positivity : 0≤((2:ℝ)^J)⁻¹)
  rw [div_eq_mul_inv] at mid ⊢
  linarith only [pay,ys,mid,ec,compare]

theorem simpleTailByBound (b : ℕ) (H : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∃K A : ℕ,∀n M : ℕ,Erdos1052.IsUnitaryPerfect n →
      exceptionalMass n (((M+2).log2+2)^K) b≤H →
      ∀W : Finset ℕ,W⊆simples n → W.card≤M+2 → (∀p∈W,A<p) → mass W≤ε := by
  let C := 2+3*upperConstant*Real.exp (2+H)
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have pos : 0<C := by dsimp [C]; positivity
  obtain ⟨d,big⟩ := exists_nat_gt (C/(ε/2)+((b:ℝ)+5))
  have ep2 : 0<ε/2 := half_pos ep
  have dc : (b:ℝ)+4<(d:ℝ) := by linarith only [big,div_pos pos ep2]
  have bd : b+4≤d := by exact_mod_cast dc.le
  have dp : 0<d := by exact_mod_cast (show (0:ℝ)<d by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have room : C/(d:ℝ)≤ε/2 := by
    have pay := (div_lt_iff₀ ep2).mp (by linarith : C/(ε/2)<d)
    apply (div_le_iff₀ (by exact_mod_cast dp)).mpr
    linarith only [pay]
  obtain ⟨A,low⟩ := lowExceptionalTail b H ep2
  refine ⟨(d+2)*d*4+1,A,?_⟩
  intro n M hn bound W ws count far
  let a := M
  let J := d+(a+2).log2+1
  let y := (J+2)^d
  have yp : 0<y := Nat.pow_pos (by dsimp [J]; omega)
  have dy : d≤y := (two_power_ge d).trans (Nat.pow_le_pow_left (by dsimp [J]; omega : 2≤J+2) d)
  have y2 : 2≤y := (show 2≤d by omega).trans dy
  have yy : y≤2*y^4 := by have := Nat.le_self_pow (by decide : 4≠0) y; omega
  have budget := (exceptional_mono n b (yy.trans (scaleUpper a d))).trans bound
  have lg : b+4≤y.log2 := bd.trans ((Nat.le_log2 yp.ne').mpr (Nat.pow_le_pow_left (by dsimp [J]; omega : 2≤J+2) d))
  let U := W.filter (fun p=>p<2*y^(b+4))
  let V := W.filter (fun p=>¬p<2*y^(b+4))
  have lo := low n y hn y2 lg budget U ((filter_subset ..).trans ws) (fun p hp=>
    ⟨far p (mem_filter.mp hp).1,(mem_filter.mp hp).2⟩)
  have hi := highExceptionalCount M hn dp budget V ((filter_subset ..).trans ws)
    ((card_le_card (filter_subset _ W)).trans count) (fun p hp=>Nat.le_of_not_gt (mem_filter.mp hp).2)
  have cut : mass U+mass V=mass W := sum_filter_add_sum_filter_not W _ _
  linarith only [lo,cut,hi.trans room]

theorem simpleTailOfExceptional (b : ℕ) (H : ℝ) {ε : ℝ} (ep : 0<ε) :
    ∃K A : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
      exceptionalMass n (((n.factorization 2+2).log2+2)^K) b≤H →
      ∀W : Finset ℕ,W⊆simples n → (∀p∈W,A<p) → mass W≤ε := by
  obtain ⟨K,A,tail⟩ := simpleTailByBound b H ep
  refine ⟨K,A,?_⟩
  intro n hn bound W ws far
  have num := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  rw [←Nat.factorization_def n Nat.prime_two] at num
  exact tail n _ hn bound W ws ((card_le_card (ws.trans (filter_subset _ _))).trans num) far

#print axioms simpleTailOfExceptional
end Erdos1052.RepeatedMassSieve.HubGap

