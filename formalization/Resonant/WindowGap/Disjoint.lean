module
public import Resonant.WindowGap.Near

@[expose] public noncomputable section
namespace Corner.WindowGap
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {v : Normal} {Y : Cylinder} {L : Levels} {ψ : Traveling}
    {N k n m j i M : ℕ} {a b c r s t C A B H p θ ε δ ρ η h x y D : ℝ}
    {d : Data N} {U : Family N} {f : Field N} {σ : Bool}
open Centers MeanWindow SingularPatch

def captured (Y : Cylinder) (L : Levels) (h : ℝ) (n m : ℕ) :=
  admissible Y m ∧ 0 < n ∧ ∀ σ, |L h n m σ| ≤ h^8

lemma unique (hv : Calibrated v) (hm : ModelSmooth Y) (hw : Waves v Y L ψ)
    (hs : Separate v Y) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ n m i j, captured Y L h n m → captured Y L h i j →
      n = i ∧ m = j := by
  filter_upwards [degree hs,level_law hw,Strip.valid hm,
    Azimuth.small.eventually (Iic_mem_nhds zero_lt_one)] with h hdeg hl ht hh n m i j hn hi
  obtain ⟨c,C,hc⟩ := hl
  have hme : m = j := hdeg m j hn.1 hi.1
    ⟨_,hn.2.2 false,(hc.1 n m false).1⟩ ⟨_,hi.2.2 false,(hc.1 i j false).1⟩
  subst j
  obtain ⟨R⟩ := Azimuth.spectrum hv ht
  have hpow : h^8 ≤ h^3 := pow_le_pow_of_le_one ht.hp.le hh (by decide)
  exact ⟨isolated R hc hi.1 hi.2.1 (fun σ => (hi.2.2 σ).trans hpow)
    ((hn.2.2 false).trans hpow), rfl⟩

lemma capture (hv : Calibrated v) (hm : ModelSmooth Y) (hw : Waves v Y L ψ)
    (hp : 10 ≤ p) :
    ∀ᶠ H in 𝓝[>] (0:ℝ), ∀ n m, Center Y L H n m →
      ∀ x ∈ region H p, captured Y L x n m := by
  obtain ⟨D,hD,ht⟩ := transport hv hm hw hp
  filter_upwards [ht,ratio hp,Quartic.high_escape 1,eventually_mem_nhdsWithin,
    Azimuth.small_pow (k := 2) (show 0 < 2 by decide) (show 0 < 1/(2^8*D) by positivity)]
    with H ht hr hn hH h₀ n m hc x hx
  change 0 < H at hH
  have ha := (lt_div_iff₀ (by positivity : 0 < 2^8*D)).mp h₀
  refine ⟨hc.1,hn n hc.2.1,fun σ => (ht n m hc x hx σ).trans ?_⟩
  have hh : D * H^10 ≤ (H/2)^8 := by
    linarith only [mul_le_mul_of_nonneg_right ha.le (pow_nonneg hH.le 8)]
  exact hh.trans (pow_le_pow_left₀ (by positivity) (hr x hx).1.le _)

def separated (Y : Cylinder) (L : Levels) (p ε : ℝ) :=
  ∀ H ∈ Ioo 0 ε, ∀ h ∈ Ioo 0 ε, ∀ n m i j, Center Y L H n m → Center Y L h i j →
    (n,m) ≠ (i,j) → Disjoint (region H p) (region h p)

theorem apart (hv : Calibrated v) (hm : ModelSmooth Y) (hw : Waves v Y L ψ)
    (hs : Separate v Y) (hp : 10 ≤ p) :
    ∃ ε > 0, separated Y L p ε := by
  obtain ⟨ε,hε,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    ((capture hv hm hw hp).and (across hp (unique hv hm hw hs)))
  refine ⟨ε,hε,fun H hH h hh n m i j hc hd hn => disjoint_left.mpr ?_⟩
  intro x hx hy
  have ha := (he hH).1 n m hc x hx
  have hb := (he hh).1 i j hd x hy
  exact hn (Prod.ext_iff.mpr ((he hH).2 x hx _ _ _ _ ha hb))

end Corner.WindowGap
