module
public import Resonant.Outside.Collar

/-! A curve obtained from the foot projection, with a fixed
signed distance from the surface. -/
@[expose] public noncomputable section
namespace Corner.Outside
open Set Filter MeasureTheory Topology Metric TopologicalSpace TauCeti Physical
open scoped ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
variable {N : ℕ} {d : Data N} {hd : Geometry d} {h : ℝ} {u v : Field N}
variable {z w : Space hd} {F : Field N}
set_option maxHeartbeats 900000
open Nonlinear
variable {c C : ℝ} {U : Field N}
variable {x y : E N} {K R : ℝ}
variable {D B θ r : ℝ} {M : ℕ}
variable {f : Field N} {e a : E N} {k : ℕ}
namespace Collar
variable (T : Collar d)

def X (p : E N × ℝ) := d.atR (T.π p.1) p.2

lemma X_base (hd : Geometry d) (hy : y ∈ d.surface) : T.X (y,0) = y := by
  simp [X,Data.atR,(T.base hd hy).2]

lemma reg_base (hd : Geometry d) (hy : y ∈ d.surface) :
    ContDiffAt ℝ 1 T.ρ y ∧ ContDiffAt ℝ 1 T.π y := by
  have h := T.local_info y (T.near hd hy).self_of_nhds
  exact ⟨h.2.1.of_le (by simp),h.2.2.1.of_le (by simp)⟩

lemma X_reg (hd : Geometry d) (hy : y ∈ d.surface) :
    ContDiffAt ℝ 1 T.X (y,0) := by
  have hp := (T.reg_base hd hy).2.comp (y,(0:ℝ)) contDiffAt_fst
  have hh : ContDiffAt ℝ 1 d.normal (T.π y) := by
    rw [(T.base hd hy).2]
    exact normal_reg hd hy
  exact hp.add (contDiffAt_snd.smul (hh.comp (y,(0:ℝ)) (f := T.π ∘ Prod.fst) hp))

lemma tangent (hd : Geometry d) (hx : infDist x d.surface < T.R) (e : E N) :
    fderiv ℝ d.q (T.π x) (fderiv ℝ T.π x e) = 0 := by
  have h := T.local_info x hx
  have heq : d.q ∘ T.π =ᶠ[𝓝 x] (0 : Field N) := by
    filter_upwards [show ∀ᶠ z in 𝓝 x, infDist z d.surface < T.R from
      ((continuous_infDist_pt d.surface).continuousAt.eventually (gt_mem_nhds hx))] with z hz
    exact (T.local_info z hz).2.2.2.1.2
  have hq := (hd.gap_smooth _ h.2.2.2.1.1).differentiableAt (by simp)
  have hp := h.2.2.1.differentiableAt (by simp)
  have hh := heq.fderiv_eq (𝕜 := ℝ)
  rw [fderiv_comp x hq hp] at hh
  change (fderiv ℝ d.q (T.π x) ∘L fderiv ℝ T.π x) e = _
  simp [hh]

lemma unit_tangent (hd : Geometry d) (hy : y ∈ d.surface) :
    ∃ e : E N, ‖e‖ = 1 ∧ fderiv ℝ T.π y e = e ∧ fderiv ℝ d.q y e = 0 := by
  obtain ⟨e,he,hk⟩ := unit_kernel hd.dim (fderiv ℝ T.ρ y)
  have h := T.reg_base hd hy
  have hp := h.2.differentiableAt (by decide)
  have hr := h.1.differentiableAt (by decide)
  have hn : DifferentiableAt ℝ d.normal (T.π y) := by
    rw [(T.base hd hy).2]; exact (normal_reg hd hy).differentiableAt (by decide)
  have heq : T.π + T.ρ • (d.normal ∘ T.π) =ᶠ[𝓝 y] id := by
    filter_upwards [T.near hd hy] with x hx
    exact (T.local_info x hx).2.2.2.2.1.symm
  have hf := congrArg (fun L : E N →L[ℝ] E N => L e) (heq.fderiv_eq (𝕜 := ℝ))
  rw [fderiv_add hp (hr.smul (hn.comp _ hp)),fderiv_smul hr (hn.comp _ hp),
    (T.base hd hy).1,zero_smul,zero_add,add_apply,ContinuousLinearMap.smulRight_apply,
    hk,zero_smul,add_zero,fderiv_id,ContinuousLinearMap.id_apply] at hf
  have ht := T.tangent hd (T.near hd hy).self_of_nhds e
  rw [hf,(T.base hd hy).2] at ht
  exact ⟨e,he,hf,ht⟩

lemma X_deriv (hd : Geometry d) (hy : y ∈ d.surface) (he : fderiv ℝ T.π y e = e) :
    fderiv ℝ T.X (y,0) (e,0) = e := by
  have heq : T.X ∘ (fun w => (w,0)) = T.π := by
    ext1 w; simp [X,Data.atR]
  have h := congrArg (fun f : E N → E N => fderiv ℝ f y e) heq
  rw [fderiv_comp y ((T.X_reg hd hy).differentiableAt (by decide))
    (differentiableAt_id.prodMk (differentiableAt_const (0:ℝ))),he] at h
  have hder := (hasFDerivAt_id (𝕜 := ℝ) y).prodMk (hasFDerivAt_const (0:ℝ) y)
  have hprod : fderiv ℝ (fun w : E N => (w,(0:ℝ))) y e = (e,0) := by
    exact congrArg (fun L : E N →L[ℝ] E N × ℝ => L e) hder.fderiv
  simpa [hprod] using h

end Collar
end Corner.Outside
