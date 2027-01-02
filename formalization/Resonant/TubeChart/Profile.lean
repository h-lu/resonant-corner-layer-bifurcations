module
public import Resonant.TubeChart.Basic

@[expose] public noncomputable section
namespace Corner.TubeChart
open Set Filter Topology MeasureTheory JetPull OrthogonalTube
open scoped Classical ContDiff RealInnerProductSpace NNReal
set_option autoImplicit false
set_option maxHeartbeats 480000
variable {N : ℕ} {δ : Data N} {M : Cylinder} {ν : Normal} {U : Family N}
  {Γ : Set (E N)} {Y : ℝ → ℝ → E N} {p q : Slot} {a b c h r s t x y z ρ φ θ : ℝ}
  {W : ℝ → E N} {u v w : E N} {f : Revolution} {g : Placement}


lemma constant_inner (hw : HasDerivAt W w t) (hn : ∀ t, ‖W t‖ = 1) :
    ⟪W t,w⟫ = 0 := by
  have hh := hw.inner ℝ hw
  have he : (fun t => ⟪W t,W t⟫) = fun _ => (1:ℝ) :=
    funext fun t => by rw [real_inner_self_eq_norm_sq,hn,one_pow]
  rw [he] at hh
  have h := hh.unique (hasDerivAt_const t 1)
  rw [real_inner_comm (W t) w] at h
  linarith

lemma surface_inner (hd : Geometry δ) (hw : HasDerivAt W w t)
    (hs : ∀ s, W s ∈ δ.surface) : ⟪gradient δ.q (W t),w⟫ = 0 := by
  have hh := ((hd.gap_smooth _ (hs t).1).differentiableAt
    (by simp)).hasFDerivAt.comp_hasDerivAt t hw
  have he : δ.q ∘ W = fun _ => (0:ℝ) := funext fun s => (hs s).2
  rw [he] at hh
  exact (inner_gradient_left ..).trans (hh.unique (hasDerivAt_const t 0))

lemma boundary_inner {Ω : Set (E N)} (ho : IsOpen Ω) (hw : HasDerivAt W w t)
    (hs : ∀ s, W s ∈ frontier Ω) (hn : Outward Ω (W t) u) :
    ‖u‖ = 1 ∧ ⟪u,w⟫ = 0 := by
  obtain ⟨F,hf,hz,hg,he,rfl⟩ := hn
  have hm : IsLocalMin (F ∘ W) t := by
    filter_upwards [hw.continuousAt.eventually he] with s hh
    change F (W t) ≤ F (W s)
    rw [hz]
    exact le_of_not_gt fun h => (ho.frontier_eq ▸ hs s : W s ∈ closure Ω \ Ω).2 (hh.mpr h)
  have h := hm.hasDerivAt_eq_zero
    ((hf.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hw)
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hg)
  · rw [real_inner_smul_left,inner_gradient_left,h,mul_zero]

structure Profile (M : Cylinder) : Prop extends Strip.Frame M where
  unit : ∀ t, ‖M.n t‖ = 1
  ortho : ∀ t, ⟪M.n t,deriv M.γ t⟫ = 0

def line (M : Cylinder) (r t : ℝ) := M.γ t + r • M.n t
def slope (M : Cylinder) (r t : ℝ) := deriv M.γ t + r • deriv M.n t

namespace Profile
variable (H : Profile M)
include H

lemma smooth : ContDiff ℝ ∞ (fun p : Slot => line M p.1 p.2.1) :=
  (H.ga.comp contDiff_snd.fst).add (contDiff_fst.smul (H.ns.comp contDiff_snd.fst))

lemma dt (r t) : HasDerivAt (line M r) (slope M r t) t :=
  (H.ga.differentiable (by simp) t).hasDerivAt.add
    ((H.ns.differentiable (by simp) t).hasDerivAt.const_smul r)

lemma perp (r t) : ⟪M.n t,slope M r t⟫ = 0 := by
  rw [slope,inner_add_right,H.ortho,real_inner_smul_right,
    constant_inner (H.ns.differentiable (by simp) t).hasDerivAt H.unit,mul_zero,add_zero]

lemma length (r t) : ‖slope M r t‖ = CylinderOp.speed M r t := by
  have ha := H.pos t
  have hr := H.rho
  unfold slope CylinderOp.speed Cylinder.c
  rw [H.speed]
  field_simp

lemma square (r t) : ⟪slope M r t,slope M r t⟫ = (CylinderOp.speed M r t)^2 := by
  rw [real_inner_self_eq_norm_sq,H.length]
end Profile

lemma dr (M : Cylinder) (r t) : HasDerivAt (fun s => line M s t) (M.n t) r := by
  simpa only [one_smul] using! (((hasDerivAt_id' r).smul_const (M.n t)).const_add (M.γ t))


end Corner.TubeChart
