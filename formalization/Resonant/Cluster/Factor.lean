module
public import Resonant.Cluster.Ticks
@[expose] public noncomputable section
namespace Corner.Cluster
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Nonlinear Folds Reduce
variable {N k n m : ℕ} {B : Base N} {x y : E N} {f g φ ψ : Field N}
    {u v w p q z : X B} {U : Family N} {a b h t μ ν r s ε : ℝ}
    {c : Line} {I J : Set ℝ} {ξ η : E k}
variable {β : Weight B}
variable {A : Spectrum β U h} {T : Frame B k} {D : MatrixR k}
open Away Isolate
variable {ι : Type} {R : Regime ι} {H Λ δ : ι → ℝ}
    {V W Q : ι → X B} {F : ι → Frame B k} {M : ι → MatrixR k} {flat : Bool}
variable {l : ι → Levels k}
open Mixed Crossing
open RankOne (boxes boxes_fst boxes_small boxes_iff boxed narrow narrow_iff narrowed narrow_var shrink_fst inv_power)
open LogBounds (ref)
variable {L d : ℝ} {τ : ι → ℝ}
variable {mode : Bool} {S₀ : ι → Set ℝ} {T₀ : ι → ℝ → Frame B k} {D₀ : ι → ℝ → MatrixR k}

lemma cost_sqrt (hc : Cost R false H) :
    Cost R false (fun i => √(H i)) := by
  apply Cost.of_le (Rate.add hc (Cost.const R (1:ℝ)))
  refine Eventually.of_forall fun i => ?_
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _),Real.norm_eq_abs,norm_one]
  apply Real.sqrt_le_iff.mpr
  exact ⟨by positivity, by nlinarith [le_abs_self (H i),abs_nonneg (H i)]⟩

lemma sqrt_path {g : ι → Line} (hg : Path R τ false n g)
    (hp : ∀ᶠ i in R.l, 0 < g i (τ i))
    (hi : Cost R false (fun i => (g i (τ i))⁻¹)) :
    Path R τ false n (fun i t => √(g i t)) := by
  induction n with
  | zero =>
    exact ⟨(hg.reg.and hp).mono fun _ h => h.1.sqrt h.2.ne',cost_sqrt hg.val⟩
  | succ n ih =>
    have hh := ih hg.down
    apply hh.via_deriv
    have hi' := (cost_sqrt hi).mul (Cost.const R (2:ℝ)⁻¹)
    have hd := (Run.const R τ n (2:ℝ)).mul hh
    have hv := hg.deriv.div hd (hp.mono fun _ h =>
      (mul_pos (by norm_num) (Real.sqrt_pos.mpr h)).ne') (by
        simp only [mul_inv_rev,← Real.sqrt_inv]
        exact hi')
    apply hv.congr
    filter_upwards [hg.reg,hp] with i hr hh
    filter_upwards [nearby hr,hr.continuousAt.eventually_ne hh.ne'] with t ht hne
    exact (ht.hasDerivAt.sqrt hne).deriv

def factor (c : Line) (mode : Bool) (h t : ℝ) := √(c (tick mode h t))

lemma Setting.factor_path (E : Setting β U c) (mode : Bool)
    (ht : Tendsto τ R.l (𝓝 0)) (n : ℕ) :
    Path R τ false n (fun i => factor c mode (R.h i)) ∧
    Path R τ false n (fun i t => (factor c mode (R.h i) t)⁻¹) := by
  obtain ⟨_,_,hs,hc,hi⟩ := E.weight
  have h₁ := log_path hc (hs.mono fun _ h => h.2) mode ht n
  have h₂ := log_path hi (hs.mono fun _ h => h.2.inv h.1.ne') mode ht n
  have hp := ((tick_down mode ht).eventually hs).mono fun _ h => h.1
  have hh := sqrt_path h₁ hp h₂.val
  have hn := hp.mono fun _ h => (Real.sqrt_pos.mpr h).ne'
  exact ⟨hh,hh.inv hn (by simpa only [Real.sqrt_inv] using cost_sqrt h₂.val)⟩


end Corner.Cluster
