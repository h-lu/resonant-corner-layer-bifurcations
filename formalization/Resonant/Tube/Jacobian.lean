module
public import Resonant.Tube.Regular

@[expose] public noncomputable section
namespace Corner.Tube
open Set Filter MeasureTheory Topology Metric TopologicalSpace
open scoped Classical ContDiff RealInnerProductSpace ENNReal NNReal
set_option autoImplicit false
set_option maxHeartbeats 450000
open Physical Outside
variable {N n : ℕ} {d : Data N} {x y z u e : E N} {r s t h a b : ℝ}
  {S D K : Set (E N)} {T : Collar d} {I : Set ℝ} {ξ η : E n} {A : E n →ₗ[ℝ] E N}
  {Φ : E n → E N} {v : Model n}
open RefBuild
variable {Ψ : E N → E n} {W : Set (E n)}

lemma jac_nonzero (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) (ht : |t| < T.R) :
    jac d y t ≠ 0 := by
  obtain ⟨Φ,Ψ,W,P,h⟩ := patch hd hy
  obtain ⟨ξ,hξ,rfl⟩ := h.self_of_nhds hy
  let w : Model (N-1) := WithLp.toLp 2 (t,ξ)
  have hi := P.lift_inj_diff (v := w) hd T hξ ht
  have hn : (fderiv ℝ (lift d Φ) w).toLinearMap.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr hi
  have he := (P.surface _ hξ).normDet (v := w) hd (ranks hd.nontrivialDim).symm
  intro hz
  apply LinearMap.normDet_eq_zero_iff_ker_ne_bot.mp _ hn
  exact he.trans (by change |jac d (Φ ξ) t| * _ = 0; rw [hz,abs_zero,zero_mul])

lemma jac_zero (d : Data N) (y : E N) : jac d y 0 = 1 := by
  rw [jac,zero_smul,add_zero,LinearMap.det_id]

lemma jac_cont (d : Data N) (y : E N) : Continuous (jac d y) :=
  ContinuousLinearMap.continuous_det.comp
    (show Continuous fun t : ℝ => (ContinuousLinearMap.id ℝ (E N) + t • fderiv ℝ d.normal y)
      from continuous_const.add (continuous_id.smul continuous_const))

lemma jac_contAt (hd : Geometry d) (hy : y ∈ d.surface) (t : ℝ) :
    ContinuousAt (fun p : E N × ℝ => jac d p.1 p.2) (y,t) := by
  have hc := (normal_reg hd hy).continuousAt_fderiv one_ne_zero
  have he : ContinuousAt (fun p : E N × ℝ =>
      ContinuousLinearMap.id ℝ (E N) + p.2 • fderiv ℝ d.normal p.1) (y,t) :=
    continuousAt_const.add (continuousAt_snd.smul (hc.comp continuousAt_fst))
  exact ContinuousLinearMap.continuous_det.continuousAt.comp he

lemma jac_pos (hd : Geometry d) (T : Collar d) (hy : y ∈ d.surface) (ht : |t| < T.R) :
    0 < jac d y t := by
  by_contra! hn
  have hz : (0:ℝ) ∈ Ioo (-T.R) T.R := ⟨neg_lt_zero.mpr (T.pos hd),T.pos hd⟩
  obtain ⟨s,hs,he⟩ := isPreconnected_Ioo.intermediate_value (abs_lt.mp ht) hz
    (jac_cont d y).continuousOn (show (0:ℝ) ∈ Icc (jac d y t) (jac d y 0) from
      ⟨hn,by rw [jac_zero]; exact zero_le_one⟩)
  exact jac_nonzero hd T hy (abs_lt.mpr hs) he


end Corner.Tube
