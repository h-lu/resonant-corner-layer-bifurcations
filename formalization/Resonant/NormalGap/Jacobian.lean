module
public import Resonant.NormalGap.Schwarz

@[expose] public noncomputable section
namespace Corner.NormalGap
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 470000
variable {V f g w φ : Line} {v : Normal} {r s t a b c h q M L R δ ε γ : ℝ}
  {n : ℕ} {j : LineJet}
open Physical Outside Compression Velocity
variable {N : ℕ} {d : Data N} {D : Set (E N)} {x y : E N} {T : Collar d}
  {u ψ : Field N} {U : Family N} {χ η : Line} {B C A c₀ l : ℝ}
variable {ρ : ℝ} {k : Line}
def halfJac (d : Data N) (y : E N) (r : ℝ) := Real.sqrt (jac d y r)

def joint (d : Data N) (p : E N × ℝ) := halfJac d p.1 p.2

lemma jac_pos (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    0 < jac d y r := by
  obtain ⟨T⟩ := collar hd
  exact Tube.jac_pos hd T hy (short T hr)

lemma half_pos (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    0 < halfJac d y r := Real.sqrt_pos.mpr (jac_pos hd hy hr)

lemma half_sq (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    halfJac d y r ^ 2 = jac d y r := Real.sq_sqrt (jac_pos hd hy hr).le

lemma joint_reg (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    ContDiffAt ℝ 2 (joint d) (y,r) :=
  (jac_reg hd hy r).sqrt (jac_pos hd hy hr).ne'

lemma half_reg (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    ContDiffAt ℝ 2 (halfJac d y) r :=
  (joint_reg hd hy hr).comp (f := fun t => (y,t)) r (contDiffAt_const.prodMk contDiffAt_id)

lemma half_cont (d : Data N) (y : E N) : Continuous (halfJac d y) :=
  (Tube.jac_cont d y).sqrt

lemma half_deriv (hd : Geometry d) (hy : y ∈ d.surface) (hr : r ∈ window d) :
    deriv (halfJac d y) r = fderiv ℝ (joint d) (y,r) (0,1) := by
  have hd' := (joint_reg hd hy hr).differentiableAt (by decide)
  exact (hd'.hasFDerivAt.comp_hasDerivAt r
    ((hasDerivAt_const r y).prodMk (hasDerivAt_id' r))).deriv

structure JacBound (d : Data N) (C : ℝ) : Prop where
  pos : 0 < C
  bound : ∀ y ∈ d.surface, ∀ r ∈ window d,
    ‖fderiv ℝ (joint d) (y,r)‖ ≤ C * halfJac d y r

lemma jac_bound (hd : Geometry d) : ∃ C, JacBound d C := by
  let S := d.surface ×ˢ window d
  have hs : IsCompact S := hd.surface_compact.prod isCompact_Icc
  have hr : ContinuousOn (fun z => ‖fderiv ℝ (joint d) z‖ / joint d z) S := by
    intro z hz
    have hf := joint_reg hd hz.1 hz.2
    exact ((hf.continuousAt_fderiv (by decide)).norm.div hf.continuousAt
      (half_pos hd hz.1 hz.2).ne').continuousWithinAt
  obtain ⟨B,hB⟩ := hs.exists_bound_of_continuousOn hr
  refine ⟨|B|+1,by positivity,fun y hy r hr => ?_⟩
  apply (div_le_iff₀ (half_pos hd hy hr)).mp
  exact (le_abs_self _).trans ((hB (y,r) ⟨hy,hr⟩).trans
    ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))

lemma JacBound.radial (hb : JacBound d C) (hd : Geometry d) (hy : y ∈ d.surface)
    (hr : r ∈ window d) : |deriv (halfJac d y) r| ≤ C * halfJac d y r := by
  rw [half_deriv hd hy hr,← Real.norm_eq_abs]
  refine ((fderiv ℝ (joint d) (y,r)).le_opNorm (0,1)).trans ?_
  simpa [Prod.norm_def] using hb.bound _ hy _ hr


end Corner.NormalGap
