import OddExponentSieve1052
import ClassSieve1052
import TowerMertens1052
import ClassResidue1052

/-! Block bounds for the tall primes whose exponent has a fixed 2-adic valuation.

Let `q` be a repeated odd prime with exponent `e`, and let `t` be the 2-adic valuation of
`e`. Then `q ^ (2 ^ t) + 1` divides `q ^ e + 1`. Let `ℓ ≡ 1 (mod 2 ^ (t + 1))` be a prime and
`ρ` a residue with `ρ ^ (2 ^ t) ≡ -1 (mod ℓ)`. If `q ≡ ρ (mod ℓ)`, then `q` supplies `ℓ`.
Thus a sieve by the classes `ρ` applies to these primes `q`. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open FableSieveTail1052 (multiplicityExceptions dyadicSum telescopeBound)
open Erdos1052.PrimeSieve (upperConstant)
open Erdos1052.ClassSieve (sieveUpperClass)
open Erdos1052.APMertens (classPrimes mem_classPrimes classPrimes_mono)
open Erdos1052.TwoAdic (root root_spec class_odd root_hit type_dvd)

/-- The tall primes whose exponent has 2-adic valuation `t`. -/
def tallType (n b t : ℕ) : Finset ℕ :=
  (tall n b).filter (fun q=>padicValNat 2 (n.factorization q)=t)

/-- The tall primes whose exponent is divisible by `2 ^ (s + 1)`. -/
def tallDeep (n b s : ℕ) : Finset ℕ := (tall n b).filter (fun q=>2^(s+1)∣n.factorization q)

theorem tallType_data {n b t q : ℕ} (hq : q∈tallType n b t) :
    q∈repeats n ∧ q.Prime ∧ q∈n.primeFactors ∧ n.factorization q≠0 ∧
      padicValNat 2 (n.factorization q)=t := by
  obtain ⟨ht,v⟩ := mem_filter.mp hq
  have rep := tall_subset_repeats n b ht
  obtain ⟨pm,_,_⟩ := mem_repeats.mp rep
  have pos : n.factorization q≠0 := by
    rw [←Finsupp.mem_support_iff,Nat.support_factorization]
    exact pm
  exact ⟨rep,Nat.prime_of_mem_primeFactors pm,pm,pos,v⟩

/-- The sieve primes of type `t` up to `y` outside `E`. -/
noncomputable def classThrough (t y : ℕ) (E : Finset ℕ) : Finset ℕ := classPrimes (2^(t+1)) y\E

/-- The sieve product of type `t`. -/
noncomputable def classDensity (t y : ℕ) (E : Finset ℕ) : ℝ :=
  ∏ℓ∈classThrough t y E,(1-(ℓ:ℝ)⁻¹)

theorem classData {t y ℓ : ℕ} {E : Finset ℕ} (h : ℓ∈classThrough t y E) :
    ℓ.Prime ∧ ℓ≠2 ∧ ℓ≤y ∧ (ℓ:ZMod (2^(t+1)))=1 ∧ ℓ∉E := by
  obtain ⟨inA,out⟩ := mem_sdiff.mp h
  obtain ⟨le,pr,cls⟩ := mem_classPrimes.mp inA
  have odd := class_odd cls
  exact ⟨pr,by omega,le,cls,out⟩

theorem classFactor_nonneg {t y ℓ : ℕ} {E : Finset ℕ} (h : ℓ∈classThrough t y E) :
    0≤1-(ℓ:ℝ)⁻¹ := by
  have lo : (1:ℝ)≤ℓ := by exact_mod_cast (classData h).1.one_le
  exact sub_nonneg.mpr (inv_le_one_of_one_le₀ lo)

theorem classDensity_nonneg (t y : ℕ) (E : Finset ℕ) : 0≤classDensity t y E :=
  prod_nonneg (fun _ h=>classFactor_nonneg h)

/-- The sieve product is at most `exp (g - R)`. Here `R` is the reciprocal sum of the primes
of the class and `g` bounds the reciprocal sum of the excluded primes up to `y`. -/
theorem classDensity_le (t y : ℕ) (E : Finset ℕ) {g : ℝ}
    (eg : (∑q∈E.filter (fun q=>q≤y),(q:ℝ)⁻¹)≤g) :
    classDensity t y E ≤ Real.exp (g-∑ℓ∈classPrimes (2^(t+1)) y,(ℓ:ℝ)⁻¹) := by
  classical
  let A := classPrimes (2^(t+1)) y
  have step : classDensity t y E≤∏ℓ∈classThrough t y E,Real.exp (-(ℓ:ℝ)⁻¹) :=
    prod_le_prod (fun _ h=>classFactor_nonneg h) (fun ℓ _=>Real.one_sub_le_exp_neg _)
  rw [←Real.exp_sum] at step
  apply step.trans (Real.exp_le_exp.mpr ?_)
  have inter : A∩E⊆E.filter (fun q=>q≤y) := by
    intro ℓ hℓ
    obtain ⟨a,e⟩ := mem_inter.mp hℓ
    exact mem_filter.mpr ⟨e,(mem_classPrimes.mp a).1⟩
  have small := (sum_le_sum_of_subset_of_nonneg inter (f:=fun q : ℕ=>(q:ℝ)⁻¹)
    (fun _ _ _=>by positivity)).trans eg
  have split : (∑ℓ∈A\E,(ℓ:ℝ)⁻¹)+(∑ℓ∈A∩E,(ℓ:ℝ)⁻¹)=∑ℓ∈A,(ℓ:ℝ)⁻¹ := by
    rw [←sum_union (disjoint_sdiff_inter A E),sdiff_union_inter]
  change (∑ℓ∈A\E,-(ℓ:ℝ)⁻¹)≤g-∑ℓ∈A,(ℓ:ℝ)⁻¹
  rw [sum_neg_distrib]
  linarith only [split,small]

/-- The tall primes of type `t` in one dyadic block. -/
theorem rawBlockType {n j : ℕ} (b t : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (W : Finset ℕ)
    (ws : W⊆tallType n b t) (big : 18≤j) :
    ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ) ≤
      (2:ℝ)^j*(upperConstant*classDensity t (blockCutoff b j) (tall n b)*((j:ℝ)+1)⁻¹
        +(((j:ℝ)+1)^2)⁻¹) := by
  classical
  let D := 4*(b+2)
  let k := j/D
  let y := blockCutoff b j
  have yk : y=2^k := rfl
  let E := tall n b
  let Q := classThrough t y E
  let accepts (p : ℕ) := ∀ℓ∈Q,p%ℓ≠root t ℓ
  let V := W.filter (fun p : ℕ=>p.log2=j)
  let G := V.filter accepts
  let B := V.filter (fun p=>¬accepts p)
  have vw : V⊆W := filter_subset _ _
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have kD : k*D≤j := Nat.div_mul_le_self j D
  have k4 : 4*k≤j := by
    have : 4*k≤k*D := by
      rw [Nat.mul_comm k D]
      exact Nat.mul_le_mul_right k (by omega)
    omega
  have kb : k*(b+1)≤j/4 := by
    rw [Nat.le_div_iff_mul_le (by decide)]
    have : k*(b+1)*4≤k*D := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left k (by omega)
    omega
  have y4 : y^4≤2^j := by
    rw [yk,←pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have ypos : 0<y := by rw [yk]; positivity
  have vprime : V⊆n.primeFactors := fun p hp=>(tallType_data (ws (vw hp))).2.2.1
  have exc := multiplicityExceptions hn V Q vprime
    (fun ℓ hℓ=>⟨(classData hℓ).1,(classData hℓ).2.1⟩)
  have bsub : B⊆V.filter (fun p=>∃ℓ∈Q,ℓ∣p^n.factorization p+1) := by
    intro p hp
    obtain ⟨pv,bad⟩ := mem_filter.mp hp
    have hit : ∃ℓ∈Q,p%ℓ=root t ℓ := by
      by_contra none
      apply bad
      intro ℓ hℓ eq
      exact none ⟨ℓ,hℓ,eq⟩
    obtain ⟨ℓ,hℓ,eq⟩ := hit
    obtain ⟨pr,_,_,cls,_⟩ := classData hℓ
    have data := tallType_data (ws (vw pv))
    have first := root_hit (root_spec pr cls).2.2 eq
    exact mem_filter.mpr ⟨pv,ℓ,hℓ,first.trans (type_dvd p data.2.2.2.1 data.2.2.2.2)⟩
  have cap : ∀ℓ∈Q,n.factorization ℓ≤y^b := by
    intro ℓ hℓ
    obtain ⟨pr,odd,le,_,out⟩ := classData hℓ
    by_cases rep : ℓ∈repeats n
    · have low : ¬ℓ^b<n.factorization ℓ := fun h=>out (mem_filter.mpr ⟨rep,h⟩)
      exact (Nat.le_of_not_gt low).trans (Nat.pow_le_pow_left le b)
    · have one : n.factorization ℓ≤1 := by
        by_contra! large
        exact rep (mem_repeats.mpr ⟨by
          rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega,odd,by omega⟩)
      exact one.trans (Nat.one_le_pow _ _ ypos)
  have few : (∑ℓ∈Q,n.factorization ℓ)≤y^(b+1) := by
    have sub : Q⊆Icc 1 y := fun ℓ hℓ=>mem_Icc.mpr ⟨(classData hℓ).1.one_le,(classData hℓ).2.2.1⟩
    have cardle : Q.card≤y := by simpa using card_le_card sub
    have tot := sum_le_sum cap
    rw [sum_const,smul_eq_mul] at tot
    calc (∑ℓ∈Q,n.factorization ℓ) ≤ Q.card*y^b := tot
      _ ≤ y*y^b := Nat.mul_le_mul_right _ cardle
      _ = y^(b+1) := by rw [pow_succ,Nat.mul_comm]
  have nb : B.card≤y^(b+1) := (card_le_card bsub).trans (exc.trans few)
  have badNat : y^(b+1)*(j+1)^2≤2^j := by
    have half := squareSmall (j/2) (by omega)
    have lin : j+1≤2*(j/2+1) := by omega
    have sq : (j+1)^2≤2^(j/2) := by
      calc (j+1)^2 ≤ (2*(j/2+1))^2 := Nat.pow_le_pow_left lin 2
        _ = 4*(j/2+1)^2 := by ring
        _ ≤ 2^(j/2) := half
    have yb : y^(b+1)≤2^(j/4) := by
      rw [yk,←pow_mul]
      exact Nat.pow_le_pow_right (by decide) kb
    calc y^(b+1)*(j+1)^2 ≤ 2^(j/4)*2^(j/2) := Nat.mul_le_mul yb sq
      _ = 2^(j/4+j/2) := by rw [pow_add]
      _ ≤ 2^j := Nat.pow_le_pow_right (by decide) (by omega)
  have bad : (B.card:ℝ)≤(2:ℝ)^j*(((j:ℝ)+1)^2)⁻¹ := by
    have c1 : (B.card:ℝ)≤((y^(b+1):ℕ):ℝ) := by exact_mod_cast nb
    have c2 : ((y^(b+1):ℕ):ℝ)*((j:ℝ)+1)^2≤(2:ℝ)^j := by exact_mod_cast badNat
    have c3 : ((y^(b+1):ℕ):ℝ)≤(2:ℝ)^j*(((j:ℝ)+1)^2)⁻¹ := by
      rw [←div_eq_mul_inv,le_div_iff₀ (by positivity)]
      exact c2
    exact c1.trans c3
  have sv := sieveUpperClass j Q G (root t)
    (fun ℓ hℓ=>⟨(classData hℓ).1,(classData hℓ).2.1,
      (Nat.pow_le_pow_left (classData hℓ).2.2.1 4).trans y4⟩)
    (fun ℓ hℓ=>⟨(root_spec (classData hℓ).1 (classData hℓ).2.2.2.1).1,
      (root_spec (classData hℓ).1 (classData hℓ).2.2.2.1).2.1⟩)
    (fun p hp=>⟨(tallType_data (ws (vw (mem_filter.mp hp).1))).2.1,
      (mem_filter.mp (mem_filter.mp hp).1).2,(mem_filter.mp hp).2⟩)
  change (G.card:ℝ)≤upperConstant*2^j/((j:ℝ)+1)*classDensity t y E at sv
  have good : (G.card:ℝ)≤(2:ℝ)^j*(upperConstant*classDensity t y E*((j:ℝ)+1)⁻¹) := by
    apply sv.trans_eq
    rw [div_eq_mul_inv]
    ring
  have split : G.card+B.card=V.card := card_filter_add_card_filter_not accepts
  have splitR : (V.card:ℝ)=(G.card:ℝ)+(B.card:ℝ) := by exact_mod_cast split.symm
  change (V.card:ℝ)≤(2:ℝ)^j*(upperConstant*classDensity t y E*((j:ℝ)+1)⁻¹+(((j:ℝ)+1)^2)⁻¹)
  rw [splitR,mul_add]
  linarith only [good,bad]

/-- Primes below one dyadic level that avoid one class modulo each prime of `Q`. -/
theorem avoidedMassClass {y J : ℕ} (t : ℕ) (W Q : Finset ℕ) (pr : ∀p∈W,p.Prime)
    (qs : ∀ℓ∈Q,ℓ.Prime ∧ ℓ≠2 ∧ ℓ≤y ∧ 0<root t ℓ ∧ root t ℓ<ℓ)
    (high : ∀p∈W,2*y^4≤p) (low : ∀p∈W,p.log2<J)
    (avoid : ∀p∈W,∀ℓ∈Q,p%ℓ≠root t ℓ) :
    mass W≤upperConstant*(∏ℓ∈Q,(1-(ℓ:ℝ)⁻¹))*(1+Real.log J) := by
  classical
  have cp : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have dn : 0≤∏ℓ∈Q,(1-(ℓ:ℝ)⁻¹) := prod_nonneg (fun ℓ hℓ=>by
    have lo : (1:ℝ)≤ℓ := by exact_mod_cast (qs ℓ hℓ).1.one_le
    exact sub_nonneg.mpr (inv_le_one_of_one_le₀ lo))
  let f (j : ℕ) : ℝ := (upperConstant*∏ℓ∈Q,(1-(ℓ:ℝ)⁻¹))*((j:ℝ)+1)⁻¹
  have fn (j : ℕ) : 0≤f j := mul_nonneg (mul_nonneg cp dn) (by positivity)
  have count (j : ℕ) : ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ)≤(2:ℝ)^j*f j := by
    let V := W.filter (fun p : ℕ=>p.log2=j)
    by_cases non : V.Nonempty
    · obtain ⟨p,pm⟩ := non
      obtain ⟨pw,hj⟩ := mem_filter.mp pm
      have cut := high p pw
      have lim := Nat.lt_log2_self (n:=p)
      rw [hj,pow_succ] at lim
      have wnd : y^4≤2^j := by omega
      have sv := sieveUpperClass j Q V (root t)
        (fun ℓ hℓ=>⟨(qs ℓ hℓ).1,(qs ℓ hℓ).2.1,(Nat.pow_le_pow_left (qs ℓ hℓ).2.2.1 4).trans wnd⟩)
        (fun ℓ hℓ=>⟨(qs ℓ hℓ).2.2.2.1,(qs ℓ hℓ).2.2.2.2⟩)
        (fun r hr=>⟨pr _ (mem_filter.mp hr).1,(mem_filter.mp hr).2,avoid _ (mem_filter.mp hr).1⟩)
      apply sv.trans_eq
      dsimp only [f]
      ring
    · have empty := not_nonempty_iff_eq_empty.mp non
      change (V.card:ℝ)≤_
      rw [empty,card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) (fn j)
  have first := dyadicSum W (fun p hp=>(pr p hp).pos) count
  have sub : W.image Nat.log2⊆range J := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (low p hp)
  have middle := sum_le_sum_of_subset_of_nonneg sub (f:=f) (fun j _ _=>fn j)
  have hsum : (∑j∈range J,((j:ℝ)+1)⁻¹)=(harmonic J:ℝ) := by
    simp [harmonic,Rat.cast_sum]
  have finish : (∑j∈range J,f j)≤upperConstant*(∏ℓ∈Q,(1-(ℓ:ℝ)⁻¹))*(1+Real.log J) := by
    dsimp only [f]
    rw [←mul_sum,hsum]
    exact mul_le_mul_of_nonneg_left (harmonic_le_one_add_log J) (mul_nonneg cp dn)
  exact first.trans (middle.trans finish)

/-- The tall primes of type `t` below one dyadic level, with one fixed sieve cutoff. -/
theorem lowTypeMass {n y J : ℕ} (b t : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (yp : 0<y)
    (W : Finset ℕ) (ws : W⊆tallType n b t) (far : ∀r∈repeats n,2*y^4<r)
    (low : ∀p∈W,p.log2<J) :
    mass W ≤ (y:ℝ)⁻¹+upperConstant*classDensity t y ∅*(1+Real.log J) := by
  classical
  let Q := classThrough t y ∅
  let accepts (p : ℕ) := ∀ℓ∈Q,p%ℓ≠root t ℓ
  let V := W.filter accepts
  let B := W.filter (fun p=>¬accepts p)
  have vw : V⊆W := filter_subset _ _
  have bw : B⊆W := filter_subset _ _
  have high : ∀p∈W,2*y^4≤p := fun p hp=>(far p (tallType_data (ws hp)).1).le
  have vcost := avoidedMassClass (y:=y) (J:=J) t V Q
    (fun p hp=>(tallType_data (ws (vw hp))).2.1)
    (fun ℓ hℓ=>⟨(classData hℓ).1,(classData hℓ).2.1,(classData hℓ).2.2.1,
      (root_spec (classData hℓ).1 (classData hℓ).2.2.2.1).1,
      (root_spec (classData hℓ).1 (classData hℓ).2.2.2.1).2.1⟩)
    (fun p hp=>high p (vw hp)) (fun p hp=>low p (vw hp)) (fun p hp=>(mem_filter.mp hp).2)
  have wprime : W⊆n.primeFactors := fun p hp=>(tallType_data (ws hp)).2.2.1
  have exc := multiplicityExceptions hn W Q wprime
    (fun ℓ hℓ=>⟨(classData hℓ).1,(classData hℓ).2.1⟩)
  have bsub : B⊆W.filter (fun p=>∃ℓ∈Q,ℓ∣p^n.factorization p+1) := by
    intro p hp
    obtain ⟨pw,bad⟩ := mem_filter.mp hp
    have hit : ∃ℓ∈Q,p%ℓ=root t ℓ := by
      by_contra none
      apply bad
      intro ℓ hℓ eq
      exact none ⟨ℓ,hℓ,eq⟩
    obtain ⟨ℓ,hℓ,eq⟩ := hit
    obtain ⟨pr,_,_,cls,_⟩ := classData hℓ
    have data := tallType_data (ws pw)
    have first := root_hit (root_spec pr cls).2.2 eq
    exact mem_filter.mpr ⟨pw,ℓ,hℓ,first.trans (type_dvd p data.2.2.2.1 data.2.2.2.2)⟩
  have cap : ∀ℓ∈Q,n.factorization ℓ≤1 := by
    intro ℓ hℓ
    obtain ⟨pr,odd,le,_,_⟩ := classData hℓ
    by_contra! large
    have rep : ℓ∈repeats n := mem_repeats.mpr ⟨by
      rw [←Nat.support_factorization,Finsupp.mem_support_iff]; omega,odd,by omega⟩
    have h := far ℓ rep
    have yp4 : y≤y^4 := Nat.le_self_pow (by decide) _
    omega
  have few : (∑ℓ∈Q,n.factorization ℓ)≤y := by
    have sub : Q⊆Icc 1 y := fun ℓ hℓ=>mem_Icc.mpr ⟨(classData hℓ).1.one_le,(classData hℓ).2.2.1⟩
    have cardle : Q.card≤y := by simpa using card_le_card sub
    have tot := sum_le_sum cap
    exact (by simpa using tot : _≤Q.card).trans cardle
  have nb : B.card≤y := (card_le_card bsub).trans (exc.trans few)
  have ypr : (0:ℝ)<y := by exact_mod_cast yp
  have each : ∀p∈B,((p:ℝ)+1)⁻¹≤((y:ℝ)*(y:ℝ))⁻¹ := by
    intro p hp
    have lo := high p (bw hp)
    have sq : y^2≤y^4 := Nat.pow_le_pow_right yp (by decide)
    rw [pow_two] at sq
    have nat : y*y≤p+1 := by omega
    apply inv_anti₀ (by positivity)
    exact_mod_cast nat
  have bsum := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at bsum
  have bcost : mass B≤(y:ℝ)⁻¹ := by
    have step : (B.card:ℝ)*((y:ℝ)*(y:ℝ))⁻¹≤(y:ℝ)*((y:ℝ)*(y:ℝ))⁻¹ :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast nb) (by positivity)
    have value : (y:ℝ)*((y:ℝ)*(y:ℝ))⁻¹=(y:ℝ)⁻¹ := by field_simp
    unfold mass
    linarith only [bsum,step,value]
  have split : mass V+mass B=mass W := sum_filter_add_sum_filter_not W _ _
  change mass V≤upperConstant*classDensity t y ∅*(1+Real.log J) at vcost
  linarith only [split,vcost,bcost]

theorem geomTail {θ : ℝ} (t0 : 0≤θ) (t1 : θ<1) (k0 : ℕ) (K : Finset ℕ) (hK : ∀k∈K,k0≤k) :
    (∑k∈K,θ^k)≤θ^k0/(1-θ) := by
  have den : 0<1-θ := by linarith only [t1]
  apply telescopeBound (f:=fun k=>θ^k) (g:=fun k=>θ^k/(1-θ)) (fun _=>by positivity)
    (fun _=>div_nonneg (by positivity) den.le) _ K hK
  intro k _
  have value : θ^k/(1-θ)-θ^(k+1)/(1-θ)=θ^k := by
    rw [pow_succ]
    field_simp
  change θ^k≤θ^k/(1-θ)-θ^(k+1)/(1-θ)
  rw [value]

/-- The level of the dyadic block `j`: the tower index that the sieve cutoff reaches. -/
def level (M w j : ℕ) : ℕ := Nat.log M (j/w)

theorem level_mono (M w : ℕ) {i j : ℕ} (le : i≤j) : level M w i≤level M w j :=
  Nat.log_mono_right (Nat.div_le_div_right le)

/-- The sum of `θ ^ level / (j + 1)` over the blocks above `J`. -/
theorem classTail {M w J : ℕ} {θ : ℝ} (m2 : 2≤M) (wp : 0<w) (wJ : w≤J) (t0 : 0≤θ) (t1 : θ<1)
    (I : Finset ℕ) (hI : ∀j∈I,J≤j) :
    (∑j∈I,θ^(level M w j)*((j:ℝ)+1)⁻¹) ≤ (M:ℝ)*(θ^(level M w J)/(1-θ)) := by
  classical
  let K := I.image (level M w)
  have fiber := sum_fiberwise_of_maps_to (s:=I) (t:=K) (g:=level M w)
    (fun j hj=>mem_image_of_mem _ hj) (fun j : ℕ=>θ^(level M w j)*((j:ℝ)+1)⁻¹)
  have mr : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have inner (k : ℕ) (_ : k∈K) :
      (∑j∈I.filter (fun j=>level M w j=k),θ^(level M w j)*((j:ℝ)+1)⁻¹)≤θ^k*(M:ℝ) := by
    let F := I.filter (fun j=>level M w j=k)
    have base : 0<M^k*w := Nat.mul_pos (by positivity) wp
    have br : (0:ℝ)<((M^k*w:ℕ):ℝ) := by exact_mod_cast base
    have range (j : ℕ) (hj : j∈F) : M^k*w≤j ∧ j<M^(k+1)*w := by
      obtain ⟨ji,lv⟩ := mem_filter.mp hj
      have big : w≤j := wJ.trans (hI j ji)
      have nz : j/w≠0 := by
        have : 1≤j/w := (Nat.one_le_div_iff wp).mpr big
        omega
      have lo := Nat.pow_log_le_self M nz
      have hi := Nat.lt_pow_succ_log_self (show 1<M by omega) (j/w)
      change level M w j=k at lv
      unfold level at lv
      rw [lv] at lo hi
      exact ⟨(Nat.le_div_iff_mul_le wp).mp lo,(Nat.div_lt_iff_lt_mul wp).mp hi⟩
    have sub : F⊆Ico (M^k*w) (M^(k+1)*w) := fun j hj=>mem_Ico.mpr (range j hj)
    have card : F.card≤M^(k+1)*w := by
      have := card_le_card sub
      rw [Nat.card_Ico] at this
      omega
    have each : ∀j∈F,θ^(level M w j)*((j:ℝ)+1)⁻¹≤θ^k*(((M^k*w:ℕ):ℝ))⁻¹ := by
      intro j hj
      have lv : level M w j=k := (mem_filter.mp hj).2
      have lo : ((M^k*w:ℕ):ℝ)≤(j:ℝ) := by exact_mod_cast (range j hj).1
      rw [lv]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply inv_anti₀ br
      linarith only [lo]
    have total := sum_le_sum each
    rw [sum_const,nsmul_eq_mul] at total
    have cardR : (F.card:ℝ)≤((M^(k+1)*w:ℕ):ℝ) := by exact_mod_cast card
    have ratio : ((M^(k+1)*w:ℕ):ℝ)*(((M^k*w:ℕ):ℝ))⁻¹=(M:ℝ) := by
      push_cast
      rw [pow_succ]
      have wr : (w:ℝ)≠0 := by exact_mod_cast wp.ne'
      have pk : ((M:ℝ)^k)≠0 := by positivity
      field_simp
    have pos : 0≤θ^k*(((M^k*w:ℕ):ℝ))⁻¹ := by positivity
    have step := mul_le_mul_of_nonneg_right cardR pos
    have value : ((M^(k+1)*w:ℕ):ℝ)*(θ^k*(((M^k*w:ℕ):ℝ))⁻¹)=θ^k*(M:ℝ) := by
      rw [←ratio]
      ring
    change (∑j∈F,θ^(level M w j)*((j:ℝ)+1)⁻¹)≤θ^k*(M:ℝ)
    linarith only [total,step,value]
  have outer := sum_le_sum inner
  rw [fiber,←sum_mul] at outer
  have geom := geomTail t0 t1 (level M w J) K (by
    intro k hk
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hk
    exact level_mono M w (hI j hj))
  have scaled := mul_le_mul_of_nonneg_right geom mr.le
  calc (∑j∈I,θ^(level M w j)*((j:ℝ)+1)⁻¹) ≤ (∑k∈K,θ^k)*(M:ℝ) := outer
    _ ≤ θ^(level M w J)/(1-θ)*(M:ℝ) := scaled
    _ = (M:ℝ)*(θ^(level M w J)/(1-θ)) := by ring

/-- The tall primes of type `t` above one dyadic level. The hypothesis `tw` is the tower
bound for the primes congruent to 1 modulo `2 ^ (t + 1)`. -/
theorem highMassType {n J : ℕ} (b t : ℕ) (hn : Erdos1052.IsUnitaryPerfect n) (W : Finset ℕ)
    (ws : W⊆tallType n b t) {M X₀ : ℕ} (m2 : 2≤M)
    (tw : ∀k y : ℕ,X₀^(M^k)≤y → (k:ℝ)/(M:ℝ)≤∑ℓ∈classPrimes (2^(t+1)) y,(ℓ:ℝ)⁻¹)
    {g : ℝ} (big : 18≤J) (wJ : 4*(b+2)*(X₀.log2+1)≤J) (far : ∀p∈W,J≤p.log2)
    (eh : ∀p∈W,(∑q∈(tall n b).filter (fun q=>q≤blockCutoff b p.log2),(q:ℝ)⁻¹)≤g) :
    mass W ≤ upperConstant*Real.exp g*((M:ℝ)*(Real.exp (-(M:ℝ)⁻¹)^
      (level M (4*(b+2)*(X₀.log2+1)) J)/(1-Real.exp (-(M:ℝ)⁻¹))))+(J:ℝ)⁻¹ := by
  classical
  let w := 4*(b+2)*(X₀.log2+1)
  let θ : ℝ := Real.exp (-(M:ℝ)⁻¹)
  have mr : (0:ℝ)<M := by exact_mod_cast (show 0<M by omega)
  have t0 : 0≤θ := (Real.exp_pos _).le
  have t1 : θ<1 := by
    have inv : 0<(M:ℝ)⁻¹ := inv_pos.mpr mr
    have lt : Real.exp (-(M:ℝ)⁻¹)<Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [inv])
    rwa [Real.exp_zero] at lt
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have wp : 0<w := by dsimp only [w]; positivity
  let f (j : ℕ) : ℝ :=
    upperConstant*Real.exp g*(θ^(level M w j)*((j:ℝ)+1)⁻¹)+(((j:ℝ)+1)^2)⁻¹
  have fn (j : ℕ) : 0≤f j := by dsimp only [f]; positivity
  have count (j : ℕ) : ((W.filter (fun p : ℕ=>p.log2=j)).card:ℝ)≤(2:ℝ)^j*f j := by
    by_cases non : (W.filter (fun p : ℕ=>p.log2=j)).Nonempty
    · obtain ⟨p,pm⟩ := non
      obtain ⟨pw,hj⟩ := mem_filter.mp pm
      have above : J≤j := hj ▸ far p pw
      have local₁ := eh p pw
      rw [hj] at local₁
      have raw := rawBlockType b t hn W ws (big.trans above)
      have dens := classDensity_le t (blockCutoff b j) (tall n b) local₁
      let k := level M w j
      have wj : w≤j := wJ.trans above
      have nz : j/w≠0 := by
        have : 1≤j/w := (Nat.one_le_div_iff wp).mpr wj
        omega
      have mk : M^k≤j/w := Nat.pow_log_le_self M nz
      have reach : X₀^(M^k)≤blockCutoff b j := by
        have x0 : X₀≤2^(X₀.log2+1) := Nat.lt_log2_self.le
        have step1 : X₀^(M^k)≤(2^(X₀.log2+1))^(M^k) := Nat.pow_le_pow_left x0 _
        have expo : (X₀.log2+1)*M^k≤j/(4*(b+2)) := by
          rw [Nat.le_div_iff_mul_le (by positivity)]
          have h1 : (X₀.log2+1)*M^k*(4*(b+2))≤(X₀.log2+1)*(j/w)*(4*(b+2)) :=
            Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ mk)
          have h2 : (X₀.log2+1)*(j/w)*(4*(b+2))=j/w*w := by
            dsimp only [w]
            ring
          have h3 : j/w*w≤j := Nat.div_mul_le_self j w
          omega
        calc X₀^(M^k) ≤ (2^(X₀.log2+1))^(M^k) := step1
          _ = 2^((X₀.log2+1)*M^k) := by rw [←pow_mul]
          _ ≤ 2^(j/(4*(b+2))) := Nat.pow_le_pow_right (by decide) expo
      have towerBound := tw k (blockCutoff b j) reach
      have value : Real.exp (g-(k:ℝ)/(M:ℝ))=Real.exp g*θ^k := by
        rw [sub_eq_add_neg,Real.exp_add,←Real.exp_nat_mul]
        congr 2
        rw [div_eq_mul_inv]
        ring
      have dens2 : classDensity t (blockCutoff b j) (tall n b)≤Real.exp g*θ^k := by
        rw [←value]
        exact dens.trans (Real.exp_le_exp.mpr (by linarith only [towerBound]))
      apply raw.trans
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have pre : (0:ℝ)≤upperConstant*((j:ℝ)+1)⁻¹ := by positivity
      have m := mul_le_mul_of_nonneg_left dens2 pre
      dsimp only [f]
      linarith only [m]
    · rw [not_nonempty_iff_eq_empty.mp non,card_empty,Nat.cast_zero]
      exact mul_nonneg (by positivity) (fn j)
  have first := dyadicSum W (fun p hp=>(tallType_data (ws hp)).2.1.pos) count
  have blocks : ∀j∈W.image Nat.log2,J≤j := by
    intro j hj
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hj
    exact far p hp
  have squares := tailSquares (J:=J) (by omega) (W.image Nat.log2) blocks
  have tail := classTail (M:=M) (w:=w) (J:=J) (θ:=θ) m2 wp wJ t0 t1 (W.image Nat.log2) blocks
  have expand : (∑j∈W.image Nat.log2,f j)
      =upperConstant*Real.exp g*(∑j∈W.image Nat.log2,θ^(level M w j)*((j:ℝ)+1)⁻¹)
        +∑j∈W.image Nat.log2,(((j:ℝ)+1)^2)⁻¹ := by
    dsimp only [f]
    rw [sum_add_distrib,mul_sum]
  have pre : 0≤upperConstant*Real.exp g := by positivity
  have scaled := mul_le_mul_of_nonneg_left tail pre
  change mass W≤_ at first
  change mass W≤upperConstant*Real.exp g*((M:ℝ)*(θ^(level M w J)/(1-θ)))+(J:ℝ)⁻¹
  linarith only [first,expand,scaled,squares]

#print axioms rawBlockType
#print axioms lowTypeMass
#print axioms highMassType
end Erdos1052.RepeatedMassSieve.HubGap
