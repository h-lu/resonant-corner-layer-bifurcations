module
public import Resonant.Recurrence.Equations

@[expose] public noncomputable section
namespace Corner.Recurrence
open Set Filter Topology Metric
open scoped Classical NNReal
set_option autoImplicit false
set_option maxHeartbeats 550000
open scoped ContDiff
open MeasureTheory TopologicalSpace TauCeti Physical Outside Nonlinear Folds Reduce Away Locality
open scoped RealInnerProductSpace
variable {N : ℕ} {d e : Data N} {B : Base N} {x y : E N} {D : Set (E N)} {p f g φ : Field N}
  {i j n M : ℕ} {a b c k h r s t R C ε L A : ℝ} {u v w z : X B} {H : ℕ → ℝ}
  {v₀ : Normal} {U V : Family N} {σ : Bool}
  {ι : Type} {l : Filter ι}


open Crossing Isolate RankOne
variable {q ξ e₀ p₀ : X B} {T : Operator B}

/-- Necessary equations for a selected solution and, if requested, a normalized
kernel vector. The displacement of the mean is scaled by the current h. -/
structure Root (σ : Bool) (T : Operator B) (v e₀ p₀ q : X B) (b : ℝ) (w : X B) : Prop where
  state : w - pair B v w • v = -T (e₀ - p₀*q + (w-q)^2)
  scalar : b*pair B v w + pair B v (e₀ - p₀*q + (w-q)^2) = 0
  kernel : σ = true → ∃ ξ, ‖ξ‖ = 1 ∧
    ξ - pair B v ξ • v = -T ((2:ℝ) • ((w-q)*ξ)) ∧
    b*pair B v ξ + pair B v ((2:ℝ) • ((w-q)*ξ)) = 0

lemma represent (hg : Smooth B.d.closed g) (hh : 0 < h)
    (he : Transversality.equation (h^3) u (restricted B hg) = 0) :
    ∃ f, Solves (B.d.mean g) h f ∧ Realizes B f u := by
  let B' := Common.replace B hg
  have hz : Smooth B'.d.closed (0 : Field N) := fun _ _ => contDiffAt_const
  obtain ⟨f,hf,hu⟩ := to_solution (B := B') (u := u) hh hz he
  have h0 : B'.d.perturb 0 = B.d.mean g := by simp [Data.perturb,B',Common.replace,Data.mean]
  rw [h0] at hf
  exact ⟨f,hf,hu⟩

lemma necessary (hf : Frame B V h j a c) (hg : Smooth B.d.closed g)
    (he : Transversality.equation (h^3) u (restricted B hg) = 0)
    (hn : σ = true → ¬ (linear h u (restricted B hg)).IsInvertible)
    (h₀ : q = h⁻¹ • (restricted B hg - mean B))
    (hu : Realizes B (V h) p₀) (hw : w = h⁻¹ • (u-p₀)) :
    Root σ (RankOne.op B V j h) (vector B V j h) (err B V h) (profile h p₀) q
      (level B V j h) w := by
  have ha := hf.margin.reg
  have hh := ha.pos
  have hl := at_frame hf.margin hf.unit
  have hb : p₀ = ha.spectrum.base := ContinuousMap.ext fun x =>
    (hu x).symm.trans (ha.spectrum.base_eq x)
  subst p₀
  obtain ⟨f,hs,hf'⟩ := represent hg hh he
  have hr : Realizes B (Reduce.diff V h f) w := by
    rw [hw]
    intro x
    simp only [Reduce.diff,Pi.smul_apply,Pi.sub_apply,ContinuousMap.smul_apply,
      ContinuousMap.sub_apply,hf' x,hu x]
  obtain ⟨h₁,h₂⟩ := project hl ha.potential (solution_acts ha hg hs hr h₀)
  refine ⟨h₁,h₂,fun hσ => ?_⟩
  have hi : u = ha.spectrum.base + h • w := by
    rw [hw,smul_inv_smul₀ hh.ne',add_sub_cancel]
  have hz : restricted B hg = mean B + h • q := by
    rw [h₀,smul_inv_smul₀ hh.ne',add_sub_cancel]
  obtain ⟨ξ,hξ,hk⟩ := kernel_acts hh (hn hσ) hi hz
  exact ⟨ξ,hξ,project hl ha.potential hk⟩

end Corner.Recurrence
