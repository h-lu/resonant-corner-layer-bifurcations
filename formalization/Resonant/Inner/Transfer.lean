module
public import Resonant.Inner.Powers

@[expose] public noncomputable section
namespace Corner.Inner
open Set Filter Topology Metric
open scoped Classical NNReal ContDiff
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory TopologicalSpace Physical Nonlinear Folds Reduce Crossing Away Isolate RankOne
open Directional Prescription
open scoped RealInnerProductSpace
variable {N : ℕ} {B : Base N} {d : Data N} {D : Set (E N)} {U V : Family N}
  {v : Normal} {g φ : Field N} {χ : RealChart N} {M m i j k : ℕ}
  {H L T K P a b c r t h s γ p₀ d₀ J₂ β θ C ε ρ : ℝ} {ι : Type} {R : Regime ι}
  {p : Pulses N} {A₀ : Past N} {Ξ : ℕ → Controls → ScalarChart N}
  {W : Refs N} {Y : Set (Field N)} {w : Windows} {u : Code → Controls}
  {I J : ℕ → ℕ} {F : Code → ℕ → Chart N} {G : Code → Field N}

def Matched (p : Pulses N) (d : Data N) (D : Set (E N)) (A₀ : Past N) (W : Refs N) :=
  ∀ P : ℝ, ∀ᶠ z in short p.H, ∀ r, Box r →
    let h := moveTime p.H z
    SupLE (p.dataAt d r) (adjusted p d A₀ z.1 r h - W (p.dataAt d r) D h) (h^P / 2)

lemma matched (hh : Down p.H)
    (hV : ∀ k l : ℕ, ∀ K > (0 : ℝ), ∃ C > 0, ∀ᶠ i in atTop,
      ∀ h ∈ Icc (p.H i/2) (2*p.H i), SquareJet d (fun u x => logD l
        (fun t => adjusted p d A₀ i u t x - W (p.dataAt d u) D t x) h) k (C*(p.H i)^K)) :
    Matched p d D A₀ W := by
  intro P
  let K := max P 0 + 1
  obtain ⟨C,_,h⟩ := hV 0 0 K (by unfold K; positivity)
  have hk : P < K := (le_max_left ..).trans_lt (lt_add_one _)
  filter_upwards [(short_fst _).eventually h,clock_band hh,
    swap_order hh hk C (by norm_num : (0:ℝ) < 1/2)] with z hz ht hb r hr _ x hx
  have h' := (hz _ ht r hr).2.1 x hx
  simp only [norm_iteratedFDeriv_zero,Real.norm_eq_abs,logD,iteratedDeriv_zero,Real.exp_zero,
    mul_one] at h'
  exact h'.trans (hb.2.trans_eq (one_div_mul_eq_div _ _))

/-- Inner solutions are flat at the common reference. A single fixed order
of closeness suffices for a classical solution to lie in the chart class. -/
structure Comparison (p : Pulses N) (d : Data N) (D : Set (E N)) (W : Refs N)
    (b : ℝ) (M : ℕ) (T : ℝ) : Prop where
  down : Down p.H
  pos : 0 < T
  into : ∀ᶠ z in short p.H, ∀ r, Box r →
    let h := moveTime p.H z
    let e := p.dataAt d r
    Includes e D (W e D) b M h (h^(1+T))
  out : ∀ P : ℝ, ∀ᶠ z in short p.H, ∀ r, Box r →
    let h := moveTime p.H z
    let e := p.dataAt d r
    Constrains e D (W e D) b M h (h^P)

theorem compare (hs : Screen p d D A₀ b M K) (hm : Matched p d D A₀ W) :
    Comparison p d D W b M (K+1) := by
  have hh := hs.down
  have hp : ∀ᶠ z in short p.H, 0 < moveTime p.H z :=
    (clock_down hh).eventually eventually_mem_nhdsWithin
  refine ⟨hh,add_pos hs.pos one_pos,?_,fun P => ?_⟩
  · filter_upwards [hp,hs.into,hm (1+(K+1)),swap_order hh (lt_add_one K) 2 one_pos]
      with z h hz hw hc r hr _ _ g hg hsmall
    apply hz r hr g hg
    have h' : moveTime p.H z ^ (1+(K+1)) ≤ moveTime p.H z * p.H z.1^K / 2 := by
      rw [Real.rpow_add h,Real.rpow_one,le_div_iff₀' (by norm_num : (0:ℝ) < 2),mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_mul] using hc.1) h.le
    exact sum_halves (sup_increase hsmall h') (sup_increase (sup_rev (hw r hr))
      ((half_le_self (Real.rpow_nonneg h.le _)).trans h'))
  filter_upwards [hp,hs.out P,hm P,swap_order hh (sub_one_lt P) 2 one_pos]
    with z h hz hw hc r hr _ _ g hg
  refine sum_halves (sup_increase (hz r hr g hg) ?_) (hw r hr)
  change moveTime p.H z * p.H z.1^P ≤ moveTime p.H z^P / 2
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 2),mul_left_comm]
  have hh' := hc.2
  rw [one_mul,Real.rpow_sub_one h.ne'] at hh'
  exact (le_div_iff₀' h).mp hh'

end Corner.Inner
