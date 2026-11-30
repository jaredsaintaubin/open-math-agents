import TwoAdicBlocks1052

/-! The tall primes whose exponent is not divisible by a fixed power of 2 have a bounded
reciprocal sum. Thus a bound for the tall primes with exponent divisible by `2 ^ (s + 1)`
forces a bounded repeated prime. -/
namespace Erdos1052.RepeatedMassSieve.HubGap
open Finset FablePrefixGap1052
open Erdos1052.PrimeSieve (upperConstant)
open Erdos1052.APMertens (classPrimes tower)
open OMA.R_Erdos1052_erdos_1052_R1 (card_primeFactors_le finite_card_primeFactors)

/-- The reciprocal sum of the tall primes up to the sieve cutoff of the block of `p`. -/
noncomputable def localTall (n b p : ℕ) : ℝ :=
  ∑q∈(tall n b).filter (fun q=>q≤blockCutoff b p.log2),(q:ℝ)⁻¹

/-- A sum over tall primes splits into the deep part and the parts of each type. -/
theorem tallSplit {n : ℕ} (b s : ℕ) (S : Finset ℕ) (hS : S⊆tall n b) :
    (∑q∈S,(q:ℝ)⁻¹) = (∑q∈S.filter (fun q=>2^(s+1)∣n.factorization q),(q:ℝ)⁻¹)
      +∑t∈range (s+1),∑q∈S.filter (fun q=>¬2^(s+1)∣n.factorization q ∧
        padicValNat 2 (n.factorization q)=t),(q:ℝ)⁻¹ := by
  classical
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have parts := sum_filter_add_sum_filter_not S (fun q=>2^(s+1)∣n.factorization q)
    (fun q : ℕ=>(q:ℝ)⁻¹)
  let T := S.filter (fun q=>¬2^(s+1)∣n.factorization q)
  have maps : ∀q∈T,padicValNat 2 (n.factorization q)∈range (s+1) := by
    intro q hq
    obtain ⟨qs,nd⟩ := mem_filter.mp hq
    have pm := (mem_repeats.mp (tall_subset_repeats n b (hS qs))).1
    have pos : n.factorization q≠0 := by
      rw [←Finsupp.mem_support_iff,Nat.support_factorization]
      exact pm
    rw [padicValNat_dvd_iff_le pos] at nd
    exact mem_range.mpr (by omega)
  have fiber := sum_fiberwise_of_maps_to maps (fun q : ℕ=>(q:ℝ)⁻¹)
  have inner : ∀t∈range (s+1),
      (∑q∈T.filter (fun q=>padicValNat 2 (n.factorization q)=t),(q:ℝ)⁻¹)
      =∑q∈S.filter (fun q=>¬2^(s+1)∣n.factorization q ∧
        padicValNat 2 (n.factorization q)=t),(q:ℝ)⁻¹ := by
    intro t _
    apply sum_congr _ (fun _ _=>rfl)
    ext q
    simp only [T,mem_filter,and_assoc]
  rw [sum_congr rfl inner] at fiber
  rw [←parts,fiber]

/-- **The joint induction.** If each set of tall primes of one type has mass at most `1/2`
when the tall primes below its blocks have reciprocal sum at most `g`, then each type has
reciprocal sum at most 1. -/
theorem jointBound {n : ℕ} (s b : ℕ) {H g : ℝ}
    (deep : (∑q∈tallDeep n b s,(q:ℝ)⁻¹)≤H) (hg : H+((s:ℝ)+1)≤g)
    (step : ∀t,t≤ s → ∀W : Finset ℕ,W⊆tallType n b t → (∀p∈W,localTall n b p≤g) →
      mass W≤1/2) :
    ∀t,t≤ s → (∑q∈tallType n b t,(q:ℝ)⁻¹)≤1 := by
  classical
  have key : ∀N : ℕ,∀t,t≤ s →
      (∑q∈(tallType n b t).filter (fun q : ℕ=>q.log2<N),(q:ℝ)⁻¹)≤1 := by
    intro N
    induction N with
    | zero =>
      intro t _
      have empty : (tallType n b t).filter (fun q : ℕ=>q.log2<0)=∅ :=
        filter_false_of_mem (fun q _=>Nat.not_lt_zero _)
      rw [empty,sum_empty]
      norm_num
    | succ N ih =>
      intro t ht
      let W := (tallType n b t).filter (fun q : ℕ=>q.log2<N+1)
      have wt : W⊆tallType n b t := filter_subset _ _
      have loc : ∀p∈W,localTall n b p≤g := by
        intro p hp
        let j := p.log2
        have jN : j<N+1 := (mem_filter.mp hp).2
        let S := (tall n b).filter (fun q=>q≤blockCutoff b j)
        have sS : S⊆tall n b := filter_subset _ _
        have split := tallSplit b s S sS
        have deepPart : (∑q∈S.filter (fun q=>2^(s+1)∣n.factorization q),(q:ℝ)⁻¹)≤H := by
          have sub : S.filter (fun q=>2^(s+1)∣n.factorization q)⊆tallDeep n b s := by
            intro q hq
            obtain ⟨qs,dv⟩ := mem_filter.mp hq
            exact mem_filter.mpr ⟨sS qs,dv⟩
          exact (sum_le_sum_of_subset_of_nonneg sub (f:=fun q : ℕ=>(q:ℝ)⁻¹)
            (fun _ _ _=>by positivity)).trans deep
        have typePart : ∀t'∈range (s+1),
            (∑q∈S.filter (fun q=>¬2^(s+1)∣n.factorization q ∧
              padicValNat 2 (n.factorization q)=t'),(q:ℝ)⁻¹)≤1 := by
          intro t' ht'
          have sub : S.filter (fun q=>¬2^(s+1)∣n.factorization q ∧
              padicValNat 2 (n.factorization q)=t')
              ⊆(tallType n b t').filter (fun q : ℕ=>q.log2<N) := by
            intro q hq
            obtain ⟨qs,_,v⟩ := mem_filter.mp hq
            obtain ⟨qt,le⟩ := mem_filter.mp qs
            refine mem_filter.mpr ⟨mem_filter.mpr ⟨qt,v⟩,?_⟩
            have qpr := Nat.prime_of_mem_primeFactors
              (mem_repeats.mp (tall_subset_repeats n b qt)).1
            let k := j/(4*(b+2))
            have cut : blockCutoff b j=2^k := rfl
            rw [cut] at le
            have kpos : 1≤k := by
              by_contra! zero
              have kz : k=0 := Nat.lt_one_iff.mp zero
              rw [kz] at le
              have := qpr.two_le
              omega
            have small : k≤j/8 := Nat.div_le_div_left (by omega) (by decide)
            have below : q<2^(k+1) := lt_of_le_of_lt le (Nat.pow_lt_pow_right (by decide) (by omega))
            have lg : q.log2<k+1 := (Nat.log2_lt qpr.ne_zero).mpr below
            omega
          exact (sum_le_sum_of_subset_of_nonneg sub (f:=fun q : ℕ=>(q:ℝ)⁻¹)
            (fun _ _ _=>by positivity)).trans (ih t' (by
              have := mem_range.mp ht'
              omega))
        have types := sum_le_sum typePart
        rw [sum_const,card_range,nsmul_eq_mul,mul_one] at types
        change (∑q∈S,(q:ℝ)⁻¹)≤g
        push_cast at types
        linarith only [split,deepPart,types,hg]
      have half := step t ht W wt loc
      have double := recip_le_two_mass W (fun q hq=>(tallType_data (wt hq)).2.1.one_le)
      change (∑q∈W,(q:ℝ)⁻¹)≤1
      linarith only [half,double]
  intro t ht
  let N := (tallType n b t).sup Nat.log2+1
  have all : (tallType n b t).filter (fun q : ℕ=>q.log2<N)=tallType n b t := by
    apply filter_true_of_mem
    intro q hq
    have top : q.log2≤(tallType n b t).sup Nat.log2 := le_sup (f:=Nat.log2) hq
    exact Nat.lt_succ_of_le top
  have final := key N t ht
  rw [all] at final
  exact final

theorem towerData (t : ℕ) : ∃M X₀ : ℕ,2≤M ∧ 2≤X₀ ∧ ∀k y : ℕ,X₀^(M^k)≤y →
    (k:ℝ)/(M:ℝ)≤∑ℓ∈classPrimes (2^(t+1)) y,(ℓ:ℝ)⁻¹ := by
  haveI : NeZero (2^(t+1)) := ⟨by positivity⟩
  exact tower (2^(t+1))

/-- The tower base of type `t`. -/
noncomputable def towerM (t : ℕ) : ℕ := Classical.choose (towerData t)
/-- The tower start of type `t`. -/
noncomputable def towerX (t : ℕ) : ℕ := Classical.choose (Classical.choose_spec (towerData t))

theorem tower_spec (t : ℕ) : 2≤towerM t ∧ 2≤towerX t ∧ ∀k y : ℕ,(towerX t)^((towerM t)^k)≤y →
    (k:ℝ)/(towerM t:ℝ)≤∑ℓ∈classPrimes (2^(t+1)) y,(ℓ:ℝ)⁻¹ :=
  Classical.choose_spec (Classical.choose_spec (towerData t))

/-- The ratio of the tower of type `t`. -/
noncomputable def towerθ (t : ℕ) : ℝ := Real.exp (-(towerM t:ℝ)⁻¹)

theorem towerθ_data (t : ℕ) : 0<towerθ t ∧ towerθ t<1 := by
  have mr : (0:ℝ)<towerM t := by exact_mod_cast (show 0<towerM t by have := (tower_spec t).1; omega)
  have inv : 0<(towerM t:ℝ)⁻¹ := inv_pos.mpr mr
  have lt : Real.exp (-(towerM t:ℝ)⁻¹)<Real.exp 0 := Real.exp_lt_exp.mpr (by linarith only [inv])
  rw [Real.exp_zero] at lt
  exact ⟨Real.exp_pos _,lt⟩

/-- The width of the levels of type `t`. -/
noncomputable def towerW (b t : ℕ) : ℕ := 4*(b+2)*((towerX t).log2+1)

theorem finiteThreshold (P : ℕ→ℕ→Prop) (mono : ∀t J J',J≤J' → P t J → P t J')
    (ex : ∀t,∃J,P t J) (s : ℕ) : ∃J,∀t,t≤ s → P t J := by
  induction s with
  | zero =>
    obtain ⟨J,h⟩ := ex 0
    exact ⟨J,fun t ht=>by rw [Nat.le_zero.mp ht]; exact h⟩
  | succ s ih =>
    obtain ⟨J₁,h₁⟩ := ih
    obtain ⟨J₂,h₂⟩ := ex (s+1)
    refine ⟨max J₁ J₂,fun t ht=>?_⟩
    rcases Nat.lt_or_ge t (s+1) with lt | ge
    · exact mono t J₁ _ (le_max_left ..) (h₁ t (by omega))
    · have eq : t=s+1 := by omega
      subst eq
      exact mono _ J₂ _ (le_max_right ..) h₂

/-- The condition on the level `J` for the blocks above `J` of type `t`. -/
def HighOK (b : ℕ) (g : ℝ) (t J : ℕ) : Prop :=
  18≤J ∧ towerW b t≤J ∧
    upperConstant*Real.exp g*((towerM t:ℝ)*(towerθ t^(level (towerM t) (towerW b t) J)/
      (1-towerθ t)))+(J:ℝ)⁻¹≤1/4

theorem highOK_mono (b : ℕ) (g : ℝ) (t J J' : ℕ) (le : J≤J') (h : HighOK b g t J) :
    HighOK b g t J' := by
  obtain ⟨h18,hw,bound⟩ := h
  obtain ⟨t0,t1⟩ := towerθ_data t
  refine ⟨h18.trans le,hw.trans le,?_⟩
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have lv := level_mono (towerM t) (towerW b t) le
  have pw : towerθ t^(level (towerM t) (towerW b t) J')≤towerθ t^(level (towerM t) (towerW b t) J) :=
    pow_le_pow_of_le_one t0.le t1.le lv
  have den : 0<1-towerθ t := by linarith only [t1]
  have mr : (0:ℝ)≤towerM t := Nat.cast_nonneg _
  have frac := div_le_div_of_nonneg_right pw den.le
  have pre : 0≤upperConstant*Real.exp g*(towerM t:ℝ) := by positivity
  have scaled := mul_le_mul_of_nonneg_left frac pre
  have jp : (0:ℝ)<J := by exact_mod_cast (show 0<J by omega)
  have inv : (J':ℝ)⁻¹≤(J:ℝ)⁻¹ := inv_anti₀ jp (by exact_mod_cast le)
  have e1 : upperConstant*Real.exp g*((towerM t:ℝ)*(towerθ t^(level (towerM t) (towerW b t) J')/
      (1-towerθ t)))=upperConstant*Real.exp g*(towerM t:ℝ)*(towerθ t^
      (level (towerM t) (towerW b t) J')/(1-towerθ t)) := by ring
  have e2 : upperConstant*Real.exp g*((towerM t:ℝ)*(towerθ t^(level (towerM t) (towerW b t) J)/
      (1-towerθ t)))=upperConstant*Real.exp g*(towerM t:ℝ)*(towerθ t^
      (level (towerM t) (towerW b t) J)/(1-towerθ t)) := by ring
  linarith only [bound,scaled,inv,e1,e2]

theorem highOK_exists (b : ℕ) (g : ℝ) (t : ℕ) : ∃J,HighOK b g t J := by
  obtain ⟨t0,t1⟩ := towerθ_data t
  obtain ⟨m2,x2,_⟩ := tower_spec t
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have den : 0<1-towerθ t := by linarith only [t1]
  let c : ℝ := upperConstant*Real.exp g*(towerM t:ℝ)
  have cn : 0≤c := by dsimp only [c]; positivity
  let ε : ℝ := (1-towerθ t)/(8*c+1)
  have εp : 0<ε := by dsimp only [ε]; positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one εp t1
  let w := towerW b t
  have wp : 0<w := by dsimp only [w,towerW]; positivity
  let J := max 18 ((towerM t)^k*w)
  have jw : (towerM t)^k*w≤J := le_max_right _ _
  have wJ : w≤J := (Nat.le_mul_of_pos_left w (by positivity)).trans jw
  have j18 : 18≤J := le_max_left _ _
  refine ⟨J,j18,wJ,?_⟩
  have lv : k≤level (towerM t) w J :=
    Nat.le_log_of_pow_le (by omega) ((Nat.le_div_iff_mul_le wp).mpr jw)
  have pw : towerθ t^(level (towerM t) w J)≤ε :=
    (pow_le_pow_of_le_one t0.le t1.le lv).trans hk.le
  have frac : towerθ t^(level (towerM t) w J)/(1-towerθ t)≤(8*c+1)⁻¹ := by
    rw [div_le_iff₀ den]
    have value : (8*c+1)⁻¹*(1-towerθ t)=ε := by
      dsimp only [ε]
      rw [div_eq_mul_inv,mul_comm]
    rw [value]
    exact pw
  have scaled := mul_le_mul_of_nonneg_left frac cn
  have small : c*(8*c+1)⁻¹≤1/8 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [cn]
  have jr : (18:ℝ)≤J := by exact_mod_cast j18
  have inv : (J:ℝ)⁻¹≤1/8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [jr])
  have e : upperConstant*Real.exp g*((towerM t:ℝ)*(towerθ t^(level (towerM t) w J)/
      (1-towerθ t)))=c*(towerθ t^(level (towerM t) w J)/(1-towerθ t)) := by
    dsimp only [c]
    ring
  change upperConstant*Real.exp g*((towerM t:ℝ)*(towerθ t^(level (towerM t) w J)/
      (1-towerθ t)))+(J:ℝ)⁻¹≤1/4
  linarith only [e,scaled,small,inv]

/-- The condition on the fixed cutoff `y` for the blocks below `Jc` of type `t`. -/
def LowOK (Jc t y : ℕ) : Prop :=
  ∃k : ℕ,(towerX t)^((towerM t)^k)≤y ∧ 8≤y ∧
    upperConstant*towerθ t^k*(1+Real.log Jc)≤1/8

theorem lowOK_mono (Jc t y y' : ℕ) (le : y≤y') (h : LowOK Jc t y) : LowOK Jc t y' := by
  obtain ⟨k,reach,big,small⟩ := h
  exact ⟨k,reach.trans le,big.trans le,small⟩

theorem lowOK_exists (Jc t : ℕ) (jp : 1≤Jc) : ∃y,LowOK Jc t y := by
  obtain ⟨t0,t1⟩ := towerθ_data t
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  have lg : 0≤Real.log Jc := Real.log_nonneg (by exact_mod_cast jp)
  let c : ℝ := upperConstant*(1+Real.log Jc)
  have cn : 0≤c := by dsimp only [c]; positivity
  let ε : ℝ := (8*c+1)⁻¹
  have εp : 0<ε := by dsimp only [ε]; positivity
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one εp t1
  refine ⟨max 8 ((towerX t)^((towerM t)^k)),k,le_max_right _ _,le_max_left _ _,?_⟩
  have scaled := mul_le_mul_of_nonneg_left hk.le cn
  have small : c*(8*c+1)⁻¹≤1/8 := by
    rw [←div_eq_mul_inv,div_le_iff₀ (by positivity)]
    linarith only [cn]
  have e : upperConstant*towerθ t^k*(1+Real.log Jc)=c*towerθ t^k := by
    dsimp only [c]
    ring
  rw [e]
  exact scaled.trans small

/-- **The 2-adic hierarchy.** Let `s` and `b` be fixed and let `H` bound the reciprocal sum
of the tall primes at level `b` whose exponent is divisible by `2 ^ (s + 1)`. Then some
repeated odd prime is below a bound that depends only on `s`, `b` and `H`. -/
theorem twoAdicWitness (s b : ℕ) (H : ℝ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → (∑q∈tallDeep n b s,(q:ℝ)⁻¹)≤H → ∃r∈repeats n,r≤B := by
  classical
  obtain ⟨A,uniform⟩ := tallMassUniform
  have up : 0≤upperConstant := by dsimp [upperConstant]; positivity
  let g : ℝ := max H 0+((s:ℝ)+1)
  have g0 : 0≤g := by
    have : 0≤ max H 0 := le_max_right _ _
    have : (0:ℝ)≤(s:ℝ) := Nat.cast_nonneg _
    dsimp only [g]
    linarith
  obtain ⟨Jc,hJ⟩ := finiteThreshold (HighOK b g) (highOK_mono b g) (highOK_exists b g) s
  have jc18 : 18≤Jc := (hJ 0 (Nat.zero_le _)).1
  obtain ⟨y,hy⟩ := finiteThreshold (LowOK Jc) (lowOK_mono Jc)
    (fun t=>lowOK_exists Jc t (by omega)) s
  have y8 : 8≤y := by
    obtain ⟨_,_,big,_⟩ := hy 0 (Nat.zero_le _)
    exact big
  have yp : 0<y := by omega
  let B := max (2*y^4) ⌈Real.exp (A*(1+Real.log ((b:ℝ)+2))*(1+g))⌉₊
  refine ⟨B,?_⟩
  intro n hn ten deep
  by_contra! far
  have rfar : ∀r∈repeats n,2*y^4<r := fun r hr=>(le_max_left _ _).trans_lt (far r hr)
  have hg : H+((s:ℝ)+1)≤g := by
    have : H≤ max H 0 := le_max_left _ _
    dsimp only [g]
    linarith only [this]
  have step : ∀t,t≤ s → ∀W : Finset ℕ,W⊆tallType n b t → (∀p∈W,localTall n b p≤g) →
      mass W≤1/2 := by
    intro t ht W ws loc
    obtain ⟨t0,t1⟩ := towerθ_data t
    obtain ⟨m2,x2,tw⟩ := tower_spec t
    let Wl := W.filter (fun p : ℕ=>p.log2<Jc)
    let Wh := W.filter (fun p : ℕ=>¬p.log2<Jc)
    have lw : Wl⊆W := filter_subset _ _
    have hw : Wh⊆W := filter_subset _ _
    have split : mass Wl+mass Wh=mass W := sum_filter_add_sum_filter_not W _ _
    -- the low blocks
    have low := lowTypeMass (J:=Jc) b t hn yp Wl (lw.trans ws) rfar
      (fun p hp=>(mem_filter.mp hp).2)
    obtain ⟨k,reach,_,small⟩ := hy t ht
    have dens := classDensity_le t y ∅ (g:=0) (by simp)
    have towerBound := tw k y reach
    have value : Real.exp (0-(k:ℝ)/(towerM t:ℝ))=towerθ t^k := by
      unfold towerθ
      rw [←Real.exp_nat_mul]
      congr 1
      rw [div_eq_mul_inv]
      ring
    have dens2 : classDensity t y ∅≤towerθ t^k := by
      rw [←value]
      exact dens.trans (Real.exp_le_exp.mpr (by linarith only [towerBound]))
    have lgJ : 0≤1+Real.log Jc := by
      have := Real.log_nonneg (show (1:ℝ)≤Jc by exact_mod_cast (show 1≤Jc by omega))
      linarith only [this]
    have lowTerm : upperConstant*classDensity t y ∅*(1+Real.log Jc)≤1/8 := by
      have m := mul_le_mul_of_nonneg_left dens2 up
      have m2' := mul_le_mul_of_nonneg_right m lgJ
      linarith only [m2',small]
    have yr : (8:ℝ)≤y := by exact_mod_cast y8
    have yinv : (y:ℝ)⁻¹≤1/8 := by
      rw [inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) yr
    -- the high blocks
    obtain ⟨_,wJ,highBound⟩ := hJ t ht
    have high := highMassType (J:=Jc) (g:=g) b t hn Wh (hw.trans ws) m2 tw jc18 wJ
      (fun p hp=>Nat.le_of_not_gt (mem_filter.mp hp).2) (fun p hp=>loc p (hw hp))
    change mass Wh≤upperConstant*Real.exp g*((towerM t:ℝ)*(towerθ t^
      (level (towerM t) (towerW b t) Jc)/(1-towerθ t)))+(Jc:ℝ)⁻¹ at high
    change mass Wl≤(y:ℝ)⁻¹+upperConstant*classDensity t y ∅*(1+Real.log Jc) at low
    linarith only [split,low,lowTerm,yinv,high,highBound]
  have types := jointBound s b deep hg step
  -- the total reciprocal sum of the tall primes
  have total : (∑q∈tall n b,(q:ℝ)⁻¹)≤g := by
    have split := tallSplit b s (tall n b) (subset_refl _)
    have deepPart : (∑q∈(tall n b).filter (fun q=>2^(s+1)∣n.factorization q),(q:ℝ)⁻¹)≤H := deep
    have typePart : ∀t∈range (s+1),
        (∑q∈(tall n b).filter (fun q=>¬2^(s+1)∣n.factorization q ∧
          padicValNat 2 (n.factorization q)=t),(q:ℝ)⁻¹)≤1 := by
      intro t ht
      have sub : (tall n b).filter (fun q=>¬2^(s+1)∣n.factorization q ∧
          padicValNat 2 (n.factorization q)=t)⊆tallType n b t := by
        intro q hq
        obtain ⟨qt,_,v⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨qt,v⟩
      exact (sum_le_sum_of_subset_of_nonneg sub (f:=fun q : ℕ=>(q:ℝ)⁻¹)
        (fun _ _ _=>by positivity)).trans (types t (by
          have := mem_range.mp ht
          omega))
    have sums := sum_le_sum typePart
    rw [sum_const,card_range,nsmul_eq_mul,mul_one] at sums
    push_cast at sums
    linarith only [split,deepPart,sums,hg]
  obtain ⟨r,hr,le⟩ := uniform b n hn ten
  have rp : (0:ℝ)<r := by
    have := (Nat.prime_of_mem_primeFactors (mem_repeats.mp hr).1).pos
    exact_mod_cast this
  have lb : 0≤Real.log ((b:ℝ)+2) := Real.log_nonneg (by
    have : (0:ℝ)≤(b:ℝ) := by positivity
    linarith only [this])
  have an : (0:ℝ)≤A*(1+Real.log ((b:ℝ)+2)) := by positivity
  have chain : Real.log r≤A*(1+Real.log ((b:ℝ)+2))*(1+g) :=
    le.trans (mul_le_mul_of_nonneg_left (by linarith only [total]) an)
  have size : (r:ℝ)≤Real.exp (A*(1+Real.log ((b:ℝ)+2))*(1+g)) := by
    rw [←Real.exp_log rp]
    exact Real.exp_le_exp.mpr chain
  have rB : r≤B := by
    have ceil : r≤⌈Real.exp (A*(1+Real.log ((b:ℝ)+2))*(1+g))⌉₊ := by
      exact_mod_cast size.trans (Nat.le_ceil _)
    exact ceil.trans (le_max_right _ _)
  exact (not_lt_of_ge rB) (far r hr)

/-- The root target holds if and only if the fixed repeated primes are finite classes and,
for some `s` and `b`, the tall primes with exponent divisible by `2 ^ (s + 1)` have bounded
reciprocal sum. -/
theorem finite_iff_fixed_and_deepBounded : (type_of% @Erdos1052.erdos_1052) ↔
    FixedRepeatedFinite ∧
    ∃s b : ℕ,∃H : ℝ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n → (∑q∈tallDeep n b s,(q:ℝ)⁻¹)≤H := by
  constructor
  · intro finite
    obtain ⟨⟨H,cap⟩,fixed⟩ := finiteness_iff_mass_and_fixed.mp finite
    refine ⟨fixed,0,0,H,fun n hn=>?_⟩
    have sub : tallDeep n 0 0⊆repeats n := (filter_subset _ _).trans (tall_subset_repeats n 0)
    exact (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _=>by positivity)).trans (cap n hn)
  · rintro ⟨fixed,s,b,H,cap⟩
    obtain ⟨B,witness⟩ := twoAdicWitness s b H
    apply (finiteIffOfWitness (fun n _=>∑q∈tallDeep n b s,(q:ℝ)⁻¹) H (K:=0) (B:=B)
      (fun n hn ten small=>witness n hn ten small)).mpr
    refine ⟨fixed,?_⟩
    have empty : {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ H<∑q∈tallDeep n b s,(q:ℝ)⁻¹}=∅ := by
      apply Set.eq_empty_of_forall_notMem
      rintro n ⟨hn,large⟩
      exact (not_lt_of_ge (cap n hn)) large
    rw [empty]
    exact Set.finite_empty

/-- **Bounded 2-adic valuations.** If no repeated odd prime has an exponent divisible by
`2 ^ (s + 1)`, then some repeated odd prime is below a bound that depends only on `s`. -/
theorem boundedValuation (s : ℕ) : ∃B : ℕ,∀n : ℕ,Erdos1052.IsUnitaryPerfect n →
    10≤n.factorization 2 → (∀q∈repeats n,¬2^(s+1)∣n.factorization q) → ∃r∈repeats n,r≤B := by
  obtain ⟨B,witness⟩ := twoAdicWitness s 0 0
  refine ⟨B,fun n hn ten none=>witness n hn ten ?_⟩
  have empty : tallDeep n 0 s=∅ := by
    apply filter_false_of_mem
    intro q hq
    exact none q (tall_subset_repeats n 0 hq)
  rw [empty,sum_empty]

#print axioms jointBound
#print axioms twoAdicWitness
#print axioms finite_iff_fixed_and_deepBounded
#print axioms boundedValuation
end Erdos1052.RepeatedMassSieve.HubGap
