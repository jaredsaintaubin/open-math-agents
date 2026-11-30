import PointwiseHubGap1052
import Mathlib.NumberTheory.Harmonic.Bounds

/-! A single sieve cutoff for the simple primes whose shifted values feed
a repeated prime. Count exceptional successors once over all dyadic blocks. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open FableSieveTail1052 (SieveUpper siftSimple dyadicSum windowProduct)
open Erdos1052.PrimeSieve (upperConstant sieveUpper)

noncomputable def mass (W : Finset ℕ) : ℝ := ∑p∈W,((p:ℝ)+1)⁻¹
def primesThrough (y : ℕ) (E : Finset ℕ := ∅) := (Nat.primesLE y)\insert 2 E
noncomputable def densityTo (y : ℕ) (E : Finset ℕ := ∅) : ℝ := ∏q∈primesThrough y E,(1-(q:ℝ)⁻¹)

private theorem qData {y q : ℕ} {E : Finset ℕ} (mem : q∈primesThrough y E) : q.Prime ∧ q≠2 ∧ q≤y := by
  obtain ⟨lo,exc⟩ := mem_sdiff.mp mem
  obtain ⟨le,pr⟩ := Nat.mem_primesLE.mp lo
  exact ⟨pr,fun eq=>exc (mem_insert.mpr (Or.inl eq)),le⟩

private theorem densityNonneg (y : ℕ) (E : Finset ℕ) : 0≤densityTo y E := by
  apply prod_nonneg
  intro q hq
  have lo : (1:ℝ)≤q := by exact_mod_cast (qData hq).1.one_le
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ lo)

private theorem manyCost {W : Finset ℕ} {T : ℕ} (tp : 0<T) (large : ∀p∈W,T≤p+1) :
    mass W ≤ W.card*(T:ℝ)⁻¹ := by
  apply (sum_le_sum (g:=fun _ : ℕ=>(T:ℝ)⁻¹) ?_).trans_eq
  · simp [nsmul_eq_mul]
  · intro p hp
    apply inv_anti₀ (by exact_mod_cast tp)
    exact_mod_cast large p hp

theorem avoidedMass {y J : ℕ} (W E : Finset ℕ) (pr : ∀p∈W,p.Prime)
    (high : ∀p∈W,2*y^4≤p) (low : ∀p∈W,p.log2<J)
    (avoid : ∀p∈W,∀q∈primesThrough y E,¬q∣p+1) :
    mass W≤upperConstant*densityTo y E*(1+Real.log J) := by
  classical
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have dn := densityNonneg y E
  let f (j : ℕ) : ℝ := (upperConstant*densityTo y E)*((j:ℝ)+1)⁻¹
  have fn (j : ℕ) : 0≤f j := by dsimp [f]; positivity
  have count (j : ℕ) : ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ)≤(2:ℝ)^j*f j := by
    let V := W.filter (fun p : ℕ=>p.log2=j)
    by_cases non : V.Nonempty
    · obtain ⟨p,pm⟩ := non
      obtain ⟨pw,hj⟩ := mem_filter.mp pm
      have cut := high p pw
      have lim := Nat.lt_log2_self (n:=p)
      rw [hj,pow_succ] at lim
      have wnd : y^4≤2^j := by omega
      have sv := sieveUpper j (primesThrough y E) V (fun q hq=>⟨(qData hq).1,(qData hq).2.1,
        (Nat.pow_le_pow_left (qData hq).2.2 4).trans wnd⟩) (fun r hr=>⟨pr _ (mem_filter.mp hr).1,
        (mem_filter.mp hr).2,avoid _ (mem_filter.mp hr).1⟩)
      apply sv.trans_eq
      dsimp [f,densityTo]
      ring
    · have empty := not_nonempty_iff_eq_empty.mp non
      change (V.card:ℝ)≤_
      rw [empty,card_empty,Nat.cast_zero]
      positivity
  have first := dyadicSum W (fun p hp=>(pr p hp).pos) count
  have sub : W.image Nat.log2⊆range J := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (low p hp)
  have middle := sum_le_sum_of_subset_of_nonneg sub (f:=f) (fun j _ _=>fn j)
  have hsum : (∑j∈range J,((j:ℝ)+1)⁻¹)=(harmonic J:ℝ) := by
    simp [harmonic,Rat.cast_sum]
  have finish : (∑j∈range J,f j)≤upperConstant*densityTo y E*(1+Real.log J) := by
    dsimp [f]
    rw [←mul_sum,hsum]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) (mul_nonneg cp dn)
  exact first.trans (middle.trans finish)


theorem windowByCount {n y J T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (W E : Finset ℕ) (ws : W⊆simples n) (high : ∀p∈W,2*y^4≤p)
    (tp : 0<T) (deep : ∀p∈W,y*T≤p+1)
    (capped : (∑q∈primesThrough y E,n.factorization q)≤T) :
    mass W ≤ (y:ℝ)⁻¹+upperConstant*densityTo y E*(1+Real.log J)+
      (W.card:ℝ)*((2:ℝ)^J)⁻¹ := by
  classical
  let L := W.filter (fun p : ℕ=>p.log2<J)
  let U := W.filter (fun p : ℕ=>¬p.log2<J)
  let Q := primesThrough y E
  let accepts (p : ℕ) := ∀q∈Q,¬q∣p+1
  let V := L.filter accepts
  let B := L.filter (fun p=>¬accepts p)
  have vf : V⊆L := filter_subset _ _
  have bf : B⊆L := filter_subset _ _
  have lw : L⊆W := filter_subset _ _
  have uw : U⊆W := filter_subset _ _
  have vcost := avoidedMass (J:=J) V E (fun p hp=>(simple_prime (ws (lw (vf hp)))).1)
    (fun p hp=>high p (lw (vf hp))) (fun p hp=>(mem_filter.mp (vf hp)).2)
    (fun p hp=>(mem_filter.mp hp).2)
  have sift := siftSimple hn B Q (bf.trans (lw.trans ws)) (fun q hq=>⟨(qData hq).1,(qData hq).2.1⟩)
  have empty : B.filter accepts=∅ := by
    apply filter_false_of_mem
    exact fun p hp=>(mem_filter.mp hp).2
  change B.card≤(∑q∈Q,n.factorization q)+(B.filter accepts).card at sift
  rw [empty,card_empty,add_zero] at sift
  have nb : B.card≤T := sift.trans capped
  have bcost := manyCost (W:=B) (T:=y*T) (Nat.mul_pos yp tp) (fun p hp=>deep p (lw (bf hp)))
  have bshort : mass B≤(y:ℝ)⁻¹ := by
    push_cast at bcost
    calc
      mass B ≤ B.card*((y:ℝ)*T)⁻¹ := bcost
      _ ≤ (T:ℝ)*((y:ℝ)*T)⁻¹ := mul_le_mul_of_nonneg_right (by exact_mod_cast nb) (by positivity)
      _ = _ := by field_simp
  have usmall := card_le_card uw
  have ucost := manyCost (W:=U) (T:=2^J) (by positivity) (fun p hp=>by
    have above : J≤p.log2 := Nat.le_of_not_gt (mem_filter.mp hp).2
    have pos := (simple_prime (ws (uw hp))).1.pos
    have lower := (Nat.pow_le_pow_right (by decide : 0<2) above).trans (Nat.log2_self_le pos.ne')
    omega)
  push_cast at ucost
  have ul := ucost.trans (mul_le_mul_of_nonneg_right (show (U.card:ℝ)≤W.card by exact_mod_cast usmall) (by positivity))
  have split : mass L+mass U=mass W := sum_filter_add_sum_filter_not W _ _
  have split' : mass V+mass B=mass L := sum_filter_add_sum_filter_not L _ _
  change mass W≤_
  linarith only [split,split',ul,bshort,vcost]

theorem highWindowCost {n y J T : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (W E : Finset ℕ) (ws : W⊆simples n) (high : ∀p∈W,2*y^4≤p)
    (tp : 0<T) (deep : ∀p∈W,y*T≤p+1)
    (capped : (∑q∈primesThrough y E,n.factorization q)≤T) :
    mass W ≤ (y:ℝ)⁻¹+upperConstant*densityTo y E*(1+Real.log J)+
      ((n.factorization 2:ℝ)+2)*((2:ℝ)^J)⁻¹ := by
  have first := windowByCount (J:=J) hn yp W E ws high tp deep capped
  have card := OMA.R_Erdos1052_erdos_1052_R1.card_primeFactors_le hn
  rw [←Nat.factorization_def n Nat.prime_two] at card
  have count := (card_le_card (ws.trans (filter_subset _ _))).trans card
  have last := mul_le_mul_of_nonneg_right
    (show (W.card:ℝ)≤(n.factorization 2:ℝ)+2 by exact_mod_cast count) (by positivity : 0≤((2:ℝ)^J)⁻¹)
  linarith only [first,last]

theorem highWindow {n y J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (W E : Finset ℕ) (ws : W⊆simples n) (high : ∀p∈W,2*y^4≤p)
    (capped : ∀q∈primesThrough y E,n.factorization q≤1) :
    mass W ≤ (y:ℝ)⁻¹+upperConstant*densityTo y E*(1+Real.log J)+
      ((n.factorization 2:ℝ)+2)*((2:ℝ)^J)⁻¹ := by
  apply highWindowCost hn yp W E ws high yp
  · intro p pw
    have lo := high p pw
    have sq : y^2≤y^4 := Nat.pow_le_pow_right yp (by decide)
    rw [pow_two] at sq
    omega
  · have sub : primesThrough y E⊆Icc 1 y := fun q hq=>mem_Icc.mpr ⟨(qData hq).1.one_le,(qData hq).2.2⟩
    have few : (primesThrough y E).card≤y := by simpa using card_le_card sub
    have tot := sum_le_sum capped
    exact (by simpa using tot : _≤(primesThrough y E).card).trans few

theorem cutoffCapacity {y n : ℕ} (E : Finset ℕ)
    (inside : ∀q∈repeats n,q≤y → q∈E) :
    ∀q∈primesThrough y E,n.factorization q≤1 := by
  intro q hq
  by_contra! large
  have rep : q∈repeats n := mem_repeats.mpr ⟨by
    rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega,(qData hq).2.1,by omega⟩
  exact (mem_sdiff.mp hq).2 (mem_insert_of_mem (inside q rep (qData hq).2.2))

theorem hubWindow {n y J : ℕ} (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (far : ∀r∈repeats n,2*y^4<r) :
    mass (hubEnds n) ≤ (y:ℝ)⁻¹+upperConstant*densityTo y*(1+Real.log J)+
      ((n.factorization 2:ℝ)+2)*((2:ℝ)^J)⁻¹ := by
  apply highWindow hn yp (hubEnds n) ∅ (filter_subset ..) _ (cutoffCapacity ∅ ?_)
  · intro p pw
    have h := far (lop p) (mem_filter.mp pw).2
    have div := Nat.le_of_dvd (by omega : 0<p+1) (lop_spec p).1
    omega
  · intro q hq le
    have h := far q hq
    have yp4 : y≤y^4 := Nat.le_self_pow (by decide) _
    exfalso
    omega

theorem densityLogExcept {J d : ℕ} (jp : 0<J) (dp : 0<d) (E : Finset ℕ) {H : ℝ} (eh : (∑q∈E,(q:ℝ)⁻¹)≤H) :
    densityTo ((J+2)^d) E*(1+Real.log J)≤3*Real.exp (2+H)/(d:ℝ) := by
  let y := (J+2)^d
  let t := Real.log ((J:ℝ)+2)
  have pn := densityNonneg y E
  have jpos : (0:ℝ)<J := by exact_mod_cast jp
  have dpos : (0:ℝ)<d := by exact_mod_cast dp
  have t2 : Real.log 2≤t := Real.log_le_log (by norm_num) (by linarith)
  have jt : Real.log J≤t := Real.log_le_log jpos (by linarith)
  have size : 1+Real.log J≤3*t := by linarith only [jt,t2,Real.log_two_gt_d9]
  have rho := windowProduct y E eh
  change densityTo y E*Real.log ((y:ℝ)+1)≤Real.exp (2+H) at rho
  have yexpr : (y:ℝ)=((J:ℝ)+2)^d := by simp [y]
  have ylog : (d:ℝ)*t≤Real.log ((y:ℝ)+1) := by
    rw [yexpr,←Real.log_pow]
    apply Real.log_le_log (by positivity)
    linarith
  have cross := (mul_le_mul_of_nonneg_left ylog pn).trans rho
  apply (le_div_iff₀ dpos).mpr
  calc
    densityTo y E*(1+Real.log J)*d ≤ densityTo y E*(3*t)*d :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left size pn) dpos.le
    _ = 3*(densityTo y E*((d:ℝ)*t)) := by ring
    _ ≤ 3*Real.exp (2+H) := by linarith only [cross]

theorem densityLog {J d : ℕ} (jp : 0<J) (dp : 0<d) :
    densityTo ((J+2)^d)*(1+Real.log J)≤3*Real.exp 2/(d:ℝ) := by
  simpa using densityLogExcept jp dp ∅ (H:=0) (by simp)

#print axioms hubWindow
#print axioms densityLog
end Erdos1052.RepeatedMassSieve.HubGap

