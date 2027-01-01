module
public import Resonant.PoleSource.Profile

@[expose] public noncomputable section
namespace Corner.PoleSource
open Set Filter Topology Metric MeasureTheory TopologicalSpace
open scoped Classical NNReal ContDiff RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 480000
open Crossing Centers
open InverseSquare (Roots Expanding inverse)
variable {v : Normal} {M : Cylinder} {L : Levels} {ψ : Traveling}
  {f g : Line} {a b x y z h c r s t C A B ε δ ρ η : ℝ} {n m j i : ℕ}
  {K : Set ℝ} {U : ℝ → Levels} {σ τ : Bool} {l k d q : ℕ}
  {H : InverseSquare.Family} {S : Meridian.Scale}
variable {E : ℕ → ℕ → Set ℝ} {F : Set ℝ}
open ShapeStrip (Block)
open Away (Regime)
variable {P : Revolution} {G : Block v P} {ι : Type} {R : Regime ι} {N D : ι → ℕ}
  {X Y T : ι → ℝ}
open PoleCount (Double Point Local)
variable {X₁ X₂ : ι → ℝ}
variable (H₀ : Double G K x R N D s σ Y T)
open ShapeSpeed (path)
open PolePath
variable {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
open Strip (Plane)

def gate (z : ℝ) (q : Plane) := Curve.gate (z/Rlog q.2)

lemma gate_bound (H : Strip.Frame M) (he : M.cutoff = Curve.gate) :
    ∃ C > 0, ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ ρ z, |z| ≤ 2*Rlog h →
      Control (gate z) (ρ,h) C := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := (-2:ℝ)) (b := 2)).exists_bound_of_continuousOn
    ((contDiff_infty_iff_deriv.mp H.cut.2.1).2.continuous.continuousOn)
  have hc := abs_nonneg C
  refine ⟨1+|C| *4,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,Strip.log_pos,
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_le_atBot (-1))] with h hp hr hl ρ z hz
  change 0 < h at hp
  constructor
  · rw [gate,Real.norm_eq_abs,abs_of_nonneg Curve.gate.nonneg]
    exact Curve.gate.le_one.trans (by linarith)
  rintro (_|_)
  · exact ⟨0,hasDerivAt_const 0 (Curve.gate (z/Rlog h)),by rw [norm_zero]; positivity⟩
  have hh' : 1 ≤ |Real.log h| := by linarith only [hl,neg_le_abs (Real.log h)]
  have hx : |z/Rlog h| ≤ 2 := by
    rw [abs_div,abs_of_pos hr,div_le_iff₀ hr]; exact hz
  have hu := (hC _ (show z/Rlog h ∈ Icc (-2:ℝ) 2 from abs_le.mp hx)).trans (le_abs_self C)
  rw [Real.norm_eq_abs] at hu
  have ht : HasDerivAt (fun t => h*Real.exp t) h 0 := by
    simpa using (Real.hasDerivAt_exp 0).const_mul h
  have hs := FormSpeed.cutoff_rate H hp hl z
  have hs' := hs.comp_of_eq 0 ht (by simp)
  rw [div_mul_cancel₀ _ hp.ne'] at hs'
  refine ⟨deriv M.cutoff (z/Rlog h) * (-2 * (z/Rlog h) / Real.log h),?_,?_⟩
  · simp only [Function.comp_def,switch,he] at hs'
    rw [he]
    exact hs'
  rw [Real.norm_eq_abs,abs_mul]
  refine (mul_le_mul hu ?_ (abs_nonneg _) hc).trans (le_add_of_nonneg_left zero_le_one)
  rw [abs_div,abs_mul,abs_neg,abs_of_pos two_pos,div_le_iff₀ (one_pos.trans_le hh')]
  linarith only [hx,hh']

lemma gate_off (hh : 0 < h) (hl : 0 < Rlog h) (hz : 2*Rlog h < |z|) (ρ : ℝ) :
    gate z =ᶠ[𝓝 (ρ,h)] fun _ => 0 := by
  have hc : ContinuousAt (fun q : Plane => Rlog q.2) (ρ,h) :=
    (OpTime.log_smooth hh).continuousAt.comp (f := Prod.snd) (x := (ρ,h)) continuousAt_snd
  filter_upwards [hc.eventually (lt_mem_nhds hl),
    (hc.const_mul 2).eventually (gt_mem_nhds hz)] with q hp hq
  by_contra hne
  have hs := Curve.gate_spec.1.2.2.2 (subset_tsupport _
    (show z/Rlog q.2 ∈ Function.support (Curve.gate : Line) from hne))
  have hk : |z/Rlog q.2| < 2 := abs_lt.mpr hs
  rw [abs_div,abs_of_pos hp] at hk
  exact hq.not_ge ((div_lt_iff₀ hp).mp hk).le

end Corner.PoleSource
